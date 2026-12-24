"""Lower a closed, straight-line subset of the PKE sources into Lean.

Only the signatures, unsigned operations and Python comprehensions below are
accepted. This is a small trusted translator, not a C preprocessor or compiler.
"""
import ast
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
BEGIN = "-- Begin generated arithmetic (analysis/pke_lift.py)"
END = "-- End generated arithmetic"
SIGNATURES = {
    "ct_lte": (32, (("left", 32), ("right", 32))),
    "ct_mask": (32, (("bit", 32),)),
    "reduce_once_q": (32, (("value", 32),)),
    "reduce_q": (16, (("value", 32),)),
    "quotient_q": (32, (("value", 32),)),
    "modular_add": (16, (("left", 16), ("right", 16))),
    "modular_subtract": (16, (("left", 16), ("right", 16))),
}
# Larger numbers bind more tightly. Only the shifts by literal counts used here
# are supported. A comparison must be converted to uint32_t immediately.
PREC = {"&": 1, "<=": 2, ">>": 3, "+": 4, "-": 4, "*": 5}
TOKEN = re.compile(r"\s+|[a-zA-Z_]\w*|[0-9]+u?|>>|<=|[(),;=+*&-]")
TYPES = {"uint16_t": 16, "uint32_t": 32, "uint64_t": 64}


def cast(expr, width):
    term, size = expr
    if size == width:
        return expr
    if size == 1 and width == 32:
        return f"(if {term} then 1#32 else 0#32)", width
    if size == 1:
        raise ValueError("unconverted comparison")
    return f"(({term}).setWidth {width})", width


class Body:
    def __init__(self, source, env):
        tokens = TOKEN.findall(source)
        if "".join(tokens) != source:
            raise ValueError("unsupported C token")
        self.tokens = [t for t in reversed(tokens) if not t.isspace()]
        self.env = env

    def peek(self):
        return self.tokens[-1] if self.tokens else None

    def pop(self, expected=None):
        if not self.tokens or (expected is not None and self.peek() != expected):
            raise ValueError(f"expected {expected}, found {self.peek()}")
        return self.tokens.pop()

    def atom(self):
        t = self.pop()
        if t == "(":
            if self.peek() in TYPES:
                size = TYPES[self.pop()]
                self.pop(")")
                return cast(self.atom(), size)
            expr = self.expression()
            self.pop(")")
            return expr
        if t in self.env:
            return self.env[t]
        if t in SIGNATURES:
            size, args = SIGNATURES[t]
            self.pop("(")
            actual = []
            for i, (_, width) in enumerate(args):
                if i:
                    self.pop(",")
                word, w = self.expression()
                if width != w:
                    raise ValueError("implicit conversion in function call")
                actual.append(word)
            self.pop(")")
            return f"(c_{t} {' '.join(actual)})", size
        if re.fullmatch(r"(?:0|[1-9]\d*)u", t) and int(t[:-1]) < 2**32:
            return t[:-1] + "#32", 32
        raise ValueError(f"unsupported C atom {t}")

    def expression(self, minimum=1):
        left = self.atom()
        while PREC.get(self.peek(), 0) >= minimum:
            op = self.pop()
            if op == ">>":
                count = self.pop()
                if not re.fullmatch(r"0|[1-9]\d*", count) or left[1] < 32 or int(count) >= left[1]:
                    raise ValueError("invalid unsigned shift")
                left = (f"({left[0]} >>> {count})", left[1])
                continue
            right = self.expression(PREC[op] + 1)
            size = max(left[1], right[1])
            if size < 32 or min(left[1], right[1]) < 16:
                raise ValueError("unsupported integer promotion")
            a, b = cast(left, size)[0], cast(right, size)[0]
            op = {"&": "&&&", "<=": "≤"}.get(op, op)
            left = (f"({a} {op} {b})", 1 if op == "≤" else size)
        return left

    def statements(self, width):
        lines = []
        while self.peek() in TYPES:
            size = TYPES[self.pop()]
            name = self.pop()
            if name not in ("quotient", "remainder") or name in self.env:
                raise ValueError(f"unsupported C binding {name}")
            self.pop("=")
            rhs, w = self.expression()
            if w != size:
                raise ValueError("implicit conversion in local")
            self.pop(";")
            lines.append(f"  let {name} := {rhs}")
            self.env[name] = (name, size)
        self.pop("return")
        value, w = self.expression()
        self.pop(";")
        if self.tokens or width != w:
            raise ValueError("unexpected C return or trailing tokens")
        return "\n".join(lines + ["  " + value])


def lift_c(source):
    env = {}
    for macro in ("Q", "Q_BARRETT_MU"):
        values = re.findall(rf"^#define {macro} ([1-9][0-9]*)u$", source, re.M)
        if len(values) != 1 or int(values[0]) >= 2**32:
            raise ValueError(f"unexpected {macro} macro")
        env[macro] = (values[0] + "#32", 32)
    definitions = []
    for name, (width, params) in SIGNATURES.items():
        c_args = ", ".join(f"uint{w}_t {var}" for var, w in params)
        signature = f"static uint{width}_t {name}({c_args})"
        bodies = re.findall(rf"^{re.escape(signature)}\s*\{{([^{{}}]*)\}}", source, re.M)
        if len(bodies) != 1:
            raise ValueError(f"unexpected C definition of {name}")
        body = Body(bodies[0], {**env, **{v: (v, w) for v, w in params}})
        args = " ".join(f"({v} : BitVec {w})" for v, w in params)
        definitions.append(f"def c_{name} {args} : BitVec {width} :=\n{body.statements(width)}")
    return definitions


def lift_python(source):
    module = ast.parse(source)
    definitions = []
    for name in ("add", "subtract"):
        fns = [f for f in module.body if isinstance(f, ast.FunctionDef) and f.name == name]
        if len(fns) != 1 or fns[0].decorator_list or len(fns[0].body) != 3:
            raise ValueError(f"unexpected Python definition of {name}")
        fn = fns[0]
        setup = ast.parse("a = _poly(left)\nb = _poly(right)").body
        if [a.arg for a in fn.args.args] != ["left", "right"] or (
                [ast.dump(a) for a in fn.body[:2]] != [ast.dump(a) for a in setup]):
            raise ValueError("unexpected coefficient inputs")
        for op in ("+", "-"):
            expected = ast.parse(f"return [(x {op} y) % Q for x, y in zip(a, b)]").body[0]
            if ast.dump(expected) == ast.dump(fn.body[2]):
                definitions.append(f"def py_{name} (x y : Int) : Int := (x {op} y) % 3329")
                break
        else:
            raise ValueError("unsupported Python coefficient comprehension")
    return definitions


def generate(c, python):
    return BEGIN + "\n" + "\n\n".join(lift_c(c) + lift_python(python)) + "\n" + END


def check_block(c, python, lean):
    expected = generate(c, python)
    if lean.count(BEGIN) != 1 or lean.count(END) != 1 or expected not in lean:
        raise ValueError("Lean arithmetic differs from extracted PKE sources")


def verify():
    pkg = ROOT / "src/vcb_kem"
    params = ast.parse((pkg / "params.py").read_text(encoding="utf8"))
    constants = [a.value for a in params.body if isinstance(a, ast.Assign)
                 and any(isinstance(n, ast.Name) and n.id == "Q" for n in a.targets)]
    if len(constants) != 1 or ast.literal_eval(constants[0]) != 3329:
        raise ValueError("unexpected Python modulus")
    check_block((pkg / "_pke_native.c").read_text(encoding="utf8"),
                (pkg / "ring.py").read_text(encoding="utf8"),
                (ROOT / "formal/PKE.lean").read_text(encoding="utf8"))
    return {"c_functions": list(SIGNATURES), "python_coefficient_expressions": ["add", "subtract"]}


if __name__ == "__main__":
    pkg = ROOT / "src/vcb_kem"
    print(generate((pkg / "_pke_native.c").read_text(encoding="utf8"),
                   (pkg / "ring.py").read_text(encoding="utf8")))
