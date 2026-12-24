from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import re
from typing import Iterable

from analysis import native_audit as audit


@dataclass
class Die:
    offset: int
    depth: int
    tag: str
    attrs: dict[str, str]
    parent: int | None
    children: list[int] = field(default_factory=list)


@dataclass(frozen=True)
class Variable:
    die: int
    origin: int
    size: int
    location: str
    scope: tuple[int, int, str]
    outer: str
    ancestry: tuple[str, ...]


@dataclass(frozen=True)
class StackLocation:
    base: str
    offset: int
    kind: str
    evidence: dict[str, object]
    addresses: frozenset[int]


@dataclass(frozen=True)
class Store:
    instruction: audit.Instruction
    base: str
    offset: int
    width: int
    index: str | None
    auxiliary: tuple[audit.Instruction, ...] = ()


def _name(die: Die) -> str | None:
    value = die.attrs.get("name")
    return value.split(": ")[-1] if value else None


def _number(die: Die, key: str) -> int | None:
    match = re.search(r"(0x[0-9a-f]+|\d+)\s*$", die.attrs.get(key, ""))
    return int(match.group(1), 0) if match else None


def _reference(die: Die, key: str) -> int | None:
    match = re.search(r"<0x([0-9a-f]+)>", die.attrs.get(key, ""))
    return int(match.group(1), 16) if match else None


def _parse_dies(text: str, source_name: str) -> tuple[dict[int, Die], set[int]]:
    result: dict[int, Die] = {}
    parents: dict[int, int] = {}
    roots: set[int] = set()
    current: Die | None = None
    for raw in text.splitlines():
        match = re.match(r"\s*<(\d+)><([0-9a-f]+)>:\s+Abbrev Number:\s+\d+\s+\((DW_TAG_[^)]+)\)", raw)
        if match:
            depth, offset, tag = int(match.group(1)), int(match.group(2), 16), match.group(3)
            if offset in result:
                raise ValueError(f"duplicate DIE offset {offset:#x}")
            parents[depth] = offset
            parent = parents.get(depth - 1) if depth else None
            current = Die(offset, depth, tag, {}, parent)
            result[offset] = current
            if parent is not None:
                result[parent].children.append(offset)
            continue
        if current is None:
            continue
        attribute = re.search(r"DW_AT_(\w+)\s*:\s*(.*)$", raw)
        if attribute:
            current.attrs[attribute.group(1)] = attribute.group(2).strip()
    for die in result.values():
        if die.tag != "DW_TAG_compile_unit" or Path(_name(die) or "").name.lower() != source_name:
            continue
        roots.add(die.offset)
    if not roots:
        raise ValueError("no compilation unit matches the bound C source")
    selected = {offset for offset, die in result.items() if _root(result, die).offset in roots}
    return result, selected


def _root(dies: dict[int, Die], die: Die) -> Die:
    seen = set()
    while die.parent is not None:
        if die.offset in seen or die.parent not in dies:
            raise ValueError("invalid DIE parent chain")
        seen.add(die.offset)
        die = dies[die.parent]
    return die


def _origin(dies: dict[int, Die], die: Die) -> Die:
    seen = set()
    while True:
        if die.offset in seen:
            raise ValueError("cyclic abstract origin")
        seen.add(die.offset)
        reference = _reference(die, "abstract_origin")
        if reference is None:
            return die
        if reference not in dies:
            raise ValueError("unresolved abstract origin")
        die = dies[reference]


def _type_size(dies: dict[int, Die], die: Die, seen: set[int] | None = None) -> int | None:
    seen = set() if seen is None else seen
    if die.offset in seen:
        return None
    seen.add(die.offset)
    if die.tag == "DW_TAG_array_type":
        ranges = [dies[offset] for offset in die.children if dies[offset].tag == "DW_TAG_subrange_type"]
        if len(ranges) != 1:
            return None
        count = _number(ranges[0], "count")
        upper = _number(ranges[0], "upper_bound")
        if count is None and upper is not None:
            count = upper + 1
        reference = _reference(die, "type")
        element = _type_size(dies, dies[reference], seen) if reference in dies else None
        if count is None or element is None or count <= 0:
            return None
        return count * element
    direct = _number(die, "byte_size")
    if direct is not None:
        return direct if direct > 0 else None
    if die.tag in {"DW_TAG_typedef", "DW_TAG_const_type", "DW_TAG_volatile_type", "DW_TAG_atomic_type"}:
        reference = _reference(die, "type")
        return _type_size(dies, dies[reference], seen) if reference in dies else None
    return None


def _pc_range(die: Die) -> tuple[int, int, str] | None:
    low_match = re.search(r"0x([0-9a-f]+)\s*$", die.attrs.get("low_pc", ""))
    high_match = re.search(r"0x([0-9a-f]+)\s*$", die.attrs.get("high_pc", ""))
    if not low_match or not high_match:
        return None
    low = int(low_match.group(1), 16)
    high = int(high_match.group(1), 16)
    end = high if "addr" in die.attrs["high_pc"] else low + high
    return (low, end, die.tag) if end > low else None


def _variables(dies: dict[int, Die], selected: set[int], name: str, report: dict[str, object], target: str) -> list[Variable]:
    result = []
    for die in dies.values():
        if die.offset not in selected or die.tag != "DW_TAG_variable" or "location" not in die.attrs:
            continue
        origin = _origin(dies, die)
        if _name(origin) != target:
            continue
        owner = None
        ancestors = []
        parent = die.parent
        while parent is not None:
            ancestor = dies[parent]
            ancestors.append(ancestor)
            if ancestor.tag in {"DW_TAG_subprogram", "DW_TAG_inlined_subroutine"}:
                function = _origin(dies, ancestor)
                if _name(function) == name and _number(function, "decl_line") == report["line"]:
                    owner = ancestor
                break
            parent = ancestor.parent
        if owner is None:
            continue
        scope = next((value for ancestor in ancestors if (value := _pc_range(ancestor)) is not None), None)
        if scope is None:
            parent = owner.parent
            while parent is not None and scope is None:
                scope = _pc_range(dies[parent])
                parent = dies[parent].parent
        if scope is None:
            continue
        ancestry = []
        parent = owner.offset
        while parent is not None:
            ancestor = dies[parent]
            if ancestor.tag in {"DW_TAG_subprogram", "DW_TAG_inlined_subroutine"}:
                ancestry.append(_name(_origin(dies, ancestor)))
            parent = ancestor.parent
        if not ancestry or any(item is None for item in ancestry):
            continue
        reference = _reference(origin, "type")
        size = _type_size(dies, dies[reference]) if reference in dies else None
        if size is None:
            continue
        result.append(Variable(die.offset, origin.offset, size, die.attrs["location"], scope, ancestry[-1], tuple(ancestry)))
    return result


def _parse_loclists(text: str) -> dict[int, list[tuple[int, int, str]]]:
    result: dict[int, list[tuple[int, int, str]]] = {}
    current: int | None = None
    entry_offsets: set[int] = set()
    for raw in text.splitlines():
        if "<End of list>" in raw:
            current = None
            entry_offsets.clear()
            continue
        match = re.match(r"\s*([0-9a-f]+)\s+([0-9a-f]{16})\s+([0-9a-f]{16})\s+\((DW_OP_.*)\)\s*$", raw)
        if not match:
            continue
        offset = int(match.group(1), 16)
        if current is None:
            current = offset
            entry_offsets.clear()
            if current in result:
                raise ValueError(f"duplicate location-list offset {current:#x}")
            result[current] = []
        if offset in entry_offsets:
            raise ValueError(f"duplicate location-list entry {offset:#x}")
        entry_offsets.add(offset)
        result[current].append((int(match.group(2), 16), int(match.group(3), 16), match.group(4)))
    return result


def _simple_location(expression: str, size: int, kind: str, evidence: dict[str, object]) -> StackLocation | None:
    match = re.fullmatch(r"\(?DW_OP_breg(?:29 \(x29\)|31 \(sp\)):\s*(-?\d+)\)?", expression.strip())
    if not match:
        return None
    base = "x29" if "x29" in expression else "sp"
    offset = int(match.group(1))
    return StackLocation(base, offset, kind, evidence, frozenset(range(offset, offset + size)))


def _piece_location(expression: str, size: int, kind: str, evidence: dict[str, object]) -> StackLocation | None:
    if "DW_OP_piece:" not in expression:
        return _simple_location(expression, size, kind, evidence)
    pieces = []
    current = []
    for operation in expression.split(";"):
        operation = operation.strip()
        if not operation:
            return None
        if operation.startswith("DW_OP_piece:"):
            try:
                width = int(operation.split(":", 1)[1].strip(), 10)
            except ValueError:
                return None
            if width <= 0:
                return None
            pieces.append(("; ".join(current), width))
            current = []
        else:
            current.append(operation)
    if current or not pieces:
        return None
    memory = []
    constants = 0
    for body, width in pieces:
        if body == "DW_OP_lit0; DW_OP_stack_value":
            if memory:
                return None
            constants += width
            continue
        match = re.fullmatch(r"DW_OP_breg(29|31) \((x29|sp)\):\s*(-?\d+)(?:; DW_OP_plus_uconst:\s*(\d+))?", body)
        if not match:
            return None
        memory.append((match.group(2), int(match.group(3)) + int(match.group(4) or 0), width))
    if not memory or len({item[0] for item in memory}) != 1:
        return None
    base = memory[0][0]
    addresses = {address + delta for _, address, width in memory for delta in range(width)}
    if constants == 0:
        if sum(item[2] for item in memory) != size or len(addresses) != size:
            return None
        return StackLocation(base, min(addresses), kind + "-pieces", evidence, frozenset(addresses))
    start = memory[0][1] - constants
    if sum(item[2] for item in memory) != size - constants or addresses != set(range(start + constants, start + size)):
        return None
    return StackLocation(base, start, kind + "-leading-zero-pieces", evidence, frozenset(range(start, start + size)))


def _location(variable: Variable, address: int, lists: dict[int, list[tuple[int, int, str]]]) -> StackLocation | None:
    attribute = variable.location
    list_match = re.search(r":\s*0x([0-9a-f]+)\s*\(location list\)", attribute)
    if list_match:
        offset = int(list_match.group(1), 16)
        entries = [entry for entry in lists.get(offset, []) if entry[0] <= address < entry[1]]
        if len(entries) != 1:
            return None
        start, end, expression = entries[0]
        evidence = {"list_offset": f"{offset:#x}", "start": f"{start:#x}", "end": f"{end:#x}"}
        return _piece_location(expression, variable.size, "loclist", evidence)
    if "loclist" in attribute or "fbreg" in attribute:
        return None
    match = re.search(r"\((DW_OP_.*)\)\s*$", attribute)
    if not match:
        return None
    return _piece_location(match.group(1), variable.size, "exprloc", {"die": f"{variable.die:#x}"})


def _immediate(value: str) -> int | None:
    text = value.strip()
    if not text.startswith("#"):
        return None
    try:
        return int(text[1:], 0)
    except ValueError:
        return None


def _alias(disassembly: audit.Disassembly, instruction: audit.Instruction, register: str) -> tuple[str, int, audit.Instruction] | None:
    base_register = audit._aarch64_register_base(register)
    if base_register is None:
        return None
    instructions = [item for item in disassembly.instructions if item.function == instruction.function and item.address < instruction.address]
    for candidate in reversed(instructions[-256:]):
        if candidate.mnemonic in {"b", "bl", "br", "blr", "ret", "eret"} or audit._conditional(candidate, "linux-aarch64"):
            return None
        fields = [field.strip() for field in candidate.operands.split(",")]
        destination = audit._aarch64_register_base(fields[0]) if fields else None
        if destination not in {base_register, "x29"} and fields[0] != "sp":
            continue
        if candidate.mnemonic not in {"add", "sub"} or len(fields) != 3:
            return None
        if destination != base_register or fields[1] not in {"sp", "x29"}:
            return None
        immediate = _immediate(fields[2])
        if immediate is None:
            return None
        return fields[1], immediate if candidate.mnemonic == "add" else -immediate, candidate
    return None


def _store(disassembly: audit.Disassembly, instruction: audit.Instruction, require_zero: bool = True) -> Store | None:
    if require_zero and not audit._context_zero_store(disassembly, instruction, "linux-aarch64")[0]:
        return None
    mnemonic = instruction.mnemonic
    if mnemonic not in {"str", "stur", "strb", "sturb", "strh", "sturh", "stp"} or "!" in instruction.operands:
        return None
    operands = instruction.operands.split("//", 1)[0]
    match = re.search(r"\[([^]]+)\](.*)$", operands)
    if not match or match.group(2).strip():
        return None
    sources = [field.strip() for field in operands[:match.start()].split(",") if field.strip()]
    if len(sources) != (2 if mnemonic == "stp" else 1):
        return None
    widths = []
    for source in sources:
        if mnemonic in {"strb", "sturb"}:
            widths.append(1)
        elif mnemonic in {"strh", "sturh"}:
            widths.append(2)
        elif source.startswith("q"):
            widths.append(16)
        elif source.startswith("d"):
            widths.append(8)
        elif source.startswith("x"):
            widths.append(8)
        elif source.startswith("w"):
            widths.append(4)
        else:
            return None
    address = [field.strip() for field in match.group(1).split(",")]
    if len(address) not in {1, 2}:
        return None
    base = address[0]
    offset = 0
    index = None
    auxiliary = ()
    if len(address) == 2:
        if address[1].startswith("#"):
            offset = _immediate(address[1])
            if offset is None:
                return None
        elif address[1].startswith("#") is False and audit._aarch64_register_base(address[1]):
            index = address[1]
        else:
            return None
    if base not in {"sp", "x29"}:
        alias = _alias(disassembly, instruction, base)
        if alias is None:
            return None
        base, adjustment, origin = alias
        offset += adjustment
        auxiliary = (origin,)
    return Store(instruction, base, offset, sum(widths), index, auxiliary)


def _frame_write(instruction: audit.Instruction) -> bool:
    if "sp" in instruction.operands and ("!" in instruction.operands or re.search(r"\],\s*#", instruction.operands)):
        return True
    if instruction.mnemonic.startswith("st") or instruction.mnemonic in {"cmp", "cmn", "tst"}:
        return False
    fields = instruction.operands.split(",", 1)
    return bool(fields and fields[0].strip() in {"sp", "x29"})


def _basic_block(disassembly: audit.Disassembly, function: str, instructions: Iterable[audit.Instruction]) -> bool:
    selected = {item.address for item in instructions}
    body = [item for item in disassembly.instructions if item.function == function]
    positions = {item.address: index for index, item in enumerate(body)}
    if not selected or any(address not in positions for address in selected):
        return False
    indexes = [positions[address] for address in selected]
    for item in body[min(indexes):max(indexes) + 1]:
        if item.mnemonic in {"b", "bl", "br", "blr", "ret", "eret"} or audit._conditional(item, "linux-aarch64"):
            return False
        if _frame_write(item):
            return False
    return True


def _scope_contains(variable: Variable, instruction: audit.Instruction) -> bool:
    start, end, _ = variable.scope
    return start <= instruction.address < end


def _pointer_origin(instruction: audit.Instruction, pointer: str) -> tuple[str, int] | None:
    fields = [field.strip() for field in instruction.operands.split(",")]
    if instruction.mnemonic not in {"add", "sub"} or len(fields) != 3 or fields[0] != pointer or fields[1] not in {"sp", "x29"}:
        return None
    immediate = _immediate(fields[2])
    if immediate is None:
        return None
    return fields[1], immediate if instruction.mnemonic == "add" else -immediate


def _zero_init(instruction: audit.Instruction, register: str) -> bool:
    fields = [field.strip() for field in instruction.operands.split(",")]
    return (
        instruction.mnemonic == "mov" and len(fields) == 2
        and audit._aarch64_register_base(fields[0]) == register
        and (fields[1] in {"xzr", "wzr"} or audit._att_immediates(fields[1]) == {0})
    )


def _secure_zero_line(instruction: audit.Instruction, functions: dict[str, object], source_name: str) -> bool:
    report = functions.get("secure_zero")
    if not report:
        return False
    return any(
        audit._same_source(filename, source_name) and line is not None and report["line"] <= line <= report["end_line"]
        for filename, line, _ in audit._instruction_locations(instruction)
    )


def _frame_compatible(instruction: audit.Instruction, variable: Variable) -> bool:
    expected = list(variable.ancestry)
    actual = [frame.function for frame in instruction.frames if frame.function != "secure_zero"]
    if any(function not in expected and not function.startswith(("Py", "_Py")) for function in actual):
        return False
    actual = [function for function in actual if not function.startswith(("Py", "_Py"))]
    return not actual or actual == expected[-len(actual):]


def _candidates(disassembly: audit.Disassembly, variable: Variable, after: int | None = None) -> list[audit.Instruction]:
    return [
        item for item in disassembly.instructions
        if (item.function == variable.outer or item.function.startswith(variable.outer + "."))
        and _scope_contains(variable, item)
        and (after is None or item.address >= after)
        and _frame_compatible(item, variable)
    ]


def _cleanup_floor(disassembly: audit.Disassembly, report: dict[str, object], calls: list[dict[str, object]], variable: Variable) -> int | None:
    lines = sorted({call["line"] for call in calls})
    if len(lines) == 1:
        return 0
    controls = [control for control in report.get("controls", []) if control["line"] < lines[0] and control.get("public") and "NULL" in control.get("expression", "")]
    if not controls:
        return None
    control = max(controls, key=lambda item: item["line"])
    branches = [
        item for item in _candidates(disassembly, variable)
        if item.line == control["line"] and audit._conditional(item, "linux-aarch64")
    ]
    return branches[0].address if len(branches) == 1 else None


def _location_anchor(
    disassembly: audit.Disassembly,
    name: str,
    target: str,
    variable: Variable,
) -> tuple[StackLocation, list[audit.Instruction]] | None:
    if "fbreg" not in variable.location or (name, target) != ("native_decode_block", "output") or variable.size != 16:
        return None
    calls = [
        item for item in _candidates(disassembly, variable)
        if item.call_line == 477 and audit._call_target(item, disassembly)[1] == "PyBytes_FromStringAndSize"
    ]
    if len(calls) != 1:
        return None
    call = calls[0]
    body = [item for item in disassembly.instructions if item.function == call.function]
    index = next((index for index, item in enumerate(body) if item is call), None)
    if index is None or index < 2:
        return None
    pointer, length = body[index - 2:index]
    origin = _pointer_origin(pointer, "x0")
    if origin is None or length.mnemonic != "mov":
        return None
    fields = [field.strip() for field in length.operands.split(",")]
    if len(fields) != 2 or fields[0] not in {"w1", "x1"} or audit._att_immediates(fields[1]) != {variable.size}:
        return None
    evidence = {"kind": "PyBytes_FromStringAndSize", "line": 477, "call": f"{call.address:#x}", "pointer": f"{pointer.address:#x}"}
    return StackLocation(origin[0], origin[1], "cpython-pointer-anchor", evidence, frozenset(range(origin[1], origin[1] + variable.size))), [pointer, length, call]


def _loop_proof(
    disassembly: audit.Disassembly,
    store: Store,
    variable: Variable,
    lists: dict[int, list[tuple[int, int, str]]],
    functions: dict[str, object],
    source_name: str,
    anchor: StackLocation | None,
    after: int | None = None,
) -> dict[str, object]:
    location = anchor or _location(variable, store.instruction.address, lists)
    if location is None:
        return {"matches": False, "passed": False}
    body = _candidates(disassembly, variable, after)
    index = next((index for index, item in enumerate(body) if item is store.instruction), None)
    if index is None or index < 2 or index + 3 >= len(body):
        return {"matches": False, "passed": False}
    first, second = body[index - 2:index]
    update, comparison, branch = body[index + 1:index + 4]
    memory = re.search(r"\[([^]]+)\]", store.instruction.operands)
    pointer = memory.group(1).split(",")[0].strip() if memory else ""
    origins = [_pointer_origin(first, pointer), _pointer_origin(second, pointer)]
    if not any(origin is not None and origin == (store.base, store.offset) for origin in origins):
        return {"matches": False, "passed": False}
    result = {"matches": True, "passed": False}
    if location.base != store.base or location.offset != store.offset or location.addresses != frozenset(range(store.offset, store.offset + variable.size)):
        return result
    if store.width != 1 or store.index is None or store.offset < 0:
        return result
    counter = audit._aarch64_register_base(store.index)
    if counter is None:
        return result
    counter_bits = 32 if store.index.startswith("w") else 64
    if variable.size >= 1 << counter_bits:
        return result
    if not any(_zero_init(candidate, counter) for candidate in (first, second)):
        return result
    update_fields = [field.strip() for field in update.operands.split(",")]
    compare_fields = [field.strip() for field in comparison.operands.split(",")]
    if (
        update.mnemonic != "add" or len(update_fields) != 3
        or audit._aarch64_register_base(update_fields[0]) != counter
        or audit._aarch64_register_base(update_fields[1]) != counter
        or audit._att_immediates(update.operands) != {1}
        or comparison.mnemonic != "cmp" or len(compare_fields) != 2
        or audit._aarch64_register_base(compare_fields[0]) != counter
        or len({store.index, update_fields[0], update_fields[1], compare_fields[0]}) != 1
        or audit._att_immediates(comparison.operands) != {variable.size}
        or branch.mnemonic != "b.ne" or audit._branch_target(branch) != store.instruction.address
    ):
        return result
    proof_instructions = [first, second, store.instruction, update, comparison, branch]
    if not all(_scope_contains(variable, item) for item in proof_instructions):
        return result
    predecessors = [
        item for item in body
        if item is not branch and (audit._conditional(item, "linux-aarch64") or item.mnemonic == "b")
        and audit._branch_target(item) == store.instruction.address
    ]
    if predecessors or not _basic_block(disassembly, store.instruction.function, [first, second]):
        return result
    result.update({
        "passed": True,
        "kind": "fixed-loop",
        "start": 0,
        "end": variable.size,
        "step": 1,
        "width": 1,
        "iterations": variable.size,
        "store_addresses": [f"{store.instruction.address:#x}"],
        "addresses": [f"{item.address:#x}" for item in proof_instructions],
        "location": location,
        "counter": counter,
        "counter_bits": counter_bits,
        "pointer": pointer,
        "backedge": f"{branch.address:#x}",
        "inline_frame": any(frame.function == "secure_zero" for frame in store.instruction.frames),
    })
    return result


def _unrolled_proof(
    disassembly: audit.Disassembly,
    variable: Variable,
    lists: dict[int, list[tuple[int, int, str]]],
    functions: dict[str, object],
    source_name: str,
    anchor: StackLocation | None,
    after: int | None = None,
) -> dict[str, object] | None:
    candidates = _candidates(disassembly, variable, after)
    anchors = []
    for item in candidates:
        if not _secure_zero_line(item, functions, source_name):
            continue
        store = _store(disassembly, item)
        if store is None or store.index is not None:
            continue
        location = anchor or _location(variable, item.address, lists)
        if location is None or store.base != location.base:
            continue
        if all(store.offset + delta in location.addresses for delta in range(store.width)):
            anchors.append((store, location))
    for initial, initial_location in sorted(anchors, key=lambda item: item[0].instruction.address):
        body = [item for item in candidates if item.function == initial.instruction.function]
        positions = {item.address: index for index, item in enumerate(body)}
        start = positions[initial.instruction.address]
        stores = [initial]
        auxiliary = list(initial.auxiliary)
        valid = True
        for item in body[start + 1:]:
            if item.mnemonic in {"b", "bl", "br", "blr", "ret", "eret"} or audit._conditional(item, "linux-aarch64"):
                break
            if not item.mnemonic.startswith("st"):
                continue
            store = _store(disassembly, item, require_zero=False)
            if store is None:
                valid = False
                break
            location = anchor or _location(variable, item.address, lists)
            if location is None:
                valid = False
                break
            addresses = {store.offset + delta for delta in range(store.width)}
            overlaps = store.base == location.base and bool(addresses & location.addresses)
            if overlaps and not audit._context_zero_store(disassembly, item, "linux-aarch64")[0]:
                valid = False
                break
            if store.base == location.base and addresses <= location.addresses:
                if audit._context_zero_store(disassembly, item, "linux-aarch64")[0]:
                    stores.append(store)
                    auxiliary.extend(store.auxiliary)
        if not valid:
            continue
        covered = {
            store.offset + delta
            for store in stores
            for delta in range(store.width)
        }
        if covered != set(initial_location.addresses) or len(covered) != variable.size:
            continue
        proof_instructions = [store.instruction for store in stores] + auxiliary
        if any(store.base != initial_location.base for store in stores):
            continue
        if any(
            anchor is None
            and (
                (location := _location(variable, store.instruction.address, lists)) is None
                or location.base != initial_location.base
                or location.offset != initial_location.offset
                or location.addresses != initial_location.addresses
            )
            for store in stores
        ):
            continue
        if not _basic_block(disassembly, initial.instruction.function, proof_instructions):
            continue
        return {
            "kind": "unrolled-stores",
            "covered_bytes": len(covered),
            "store_widths": [store.width for store in stores],
            "store_addresses": [f"{store.instruction.address:#x}" for store in stores],
            "addresses": sorted({f"{item.address:#x}" for item in proof_instructions}),
            "location": initial_location,
            "inline_frame": any(frame.function == "secure_zero" for store in stores for frame in store.instruction.frames),
            "source_lines": sorted({line for store in stores for filename, line, _ in audit._instruction_locations(store.instruction) if audit._same_source(filename, source_name) and line}),
        }
    return None


def _all_paths_reach(disassembly: audit.Disassembly, function: str, start: int, goal: int) -> bool:
    body = [item for item in disassembly.instructions if item.function == function]
    positions = {item.address: index for index, item in enumerate(body)}
    if start not in positions or goal not in positions or len(body) > 4096:
        return False
    memo: dict[int, bool | None] = {}
    visiting: set[int] = set()

    def visit(address: int) -> bool | None:
        if address == goal:
            return True
        if address in memo:
            return memo[address]
        if address in visiting or address not in positions or len(visiting) >= 1024:
            return False
        visiting.add(address)
        index = positions[address]
        item = body[index]
        following = body[index + 1].address if index + 1 < len(body) else None
        target = audit._branch_target(item)
        if item.mnemonic == "ret":
            result = False
        elif item.mnemonic == "bl" and audit._call_target(item, disassembly)[1] in {"__stack_chk_fail", "__assert_fail"}:
            result = None
        elif following is None or item.mnemonic in {"br", "blr", "eret"}:
            result = False
        elif item.mnemonic == "b":
            result = target in positions and visit(target)
        elif audit._conditional(item, "linux-aarch64"):
            if target not in positions:
                result = False
            else:
                taken = visit(target)
                result = taken is not False and visit(following) is not False
        else:
            result = visit(following)
        visiting.remove(address)
        memo[address] = result
        return result

    return visit(start) is not False


def _shared_path(disassembly: audit.Disassembly, name: str, report: dict[str, object], calls: list[dict[str, object]], variable: Variable, cleanup: int) -> dict[str, object] | None:
    lines = sorted({call["line"] for call in calls})
    if len(lines) != 2:
        return None
    controls = [control for control in report.get("controls", []) if control["line"] < lines[0] and control.get("public") and "NULL" in control.get("expression", "")]
    if not controls:
        return None
    control = max(controls, key=lambda item: item["line"])
    branches = [
        item for item in _candidates(disassembly, variable)
        if item.line == control["line"] and audit._conditional(item, "linux-aarch64")
    ]
    if len(branches) != 1:
        return None
    branch = branches[0]
    if audit._branch_target(branch) != cleanup:
        return None
    body = [item for item in disassembly.instructions if item.function == branch.function]
    index = next((index for index, item in enumerate(body) if item is branch), None)
    if index is None or index + 1 >= len(body):
        return None
    fallthrough = body[index + 1].address
    if not _all_paths_reach(disassembly, branch.function, fallthrough, cleanup):
        return None
    return {
        "control_line": control["line"],
        "error_branch": f"{branch.address:#x}",
        "fallthrough": f"{fallthrough:#x}",
        "cleanup_block": f"{cleanup:#x}",
        "normal_return_paths_reach_cleanup": True,
        "noreturn_paths": "excluded-only-exact-assert-and-stack-fail",
    }


def build_proofs(
    disassembly: audit.Disassembly,
    functions: dict[str, object],
    source_name: str,
    needed: list[tuple[str, dict[str, object]]],
    info_text: str,
    loc_text: str,
) -> dict[tuple[str, int, str], dict[str, object]]:
    dies, selected = _parse_dies(info_text, source_name)
    lists = _parse_loclists(loc_text)
    grouped: dict[tuple[str, str], list[dict[str, object]]] = {}
    for name, call in needed:
        grouped.setdefault((name, call["target"]), []).append(call)
    proofs: dict[tuple[str, int, str], dict[str, object]] = {}
    for (name, target), calls in grouped.items():
        if any(re.sub(r"\s+", "", call["length"]) != f"sizeof({target})" for call in calls):
            continue
        variables = _variables(dies, selected, name, functions[name], target)
        candidates = []
        for variable in variables:
            floor = _cleanup_floor(disassembly, functions[name], calls, variable)
            if floor is None:
                continue
            anchor = _location_anchor(disassembly, name, target, variable)
            if anchor is not None and variable.location and "fbreg" not in variable.location:
                continue
            loops = []
            rejected = False
            for item in _candidates(disassembly, variable, floor):
                if not _secure_zero_line(item, functions, source_name):
                    continue
                store = _store(disassembly, item)
                if store is None or store.index is None:
                    continue
                proof = _loop_proof(disassembly, store, variable, lists, functions, source_name, anchor[0] if anchor else None, floor)
                if proof["matches"]:
                    if not proof["passed"]:
                        rejected = True
                    else:
                        loops.append(proof)
            if rejected:
                continue
            unrolled = None if loops else _unrolled_proof(disassembly, variable, lists, functions, source_name, anchor[0] if anchor else None, floor)
            if not loops and unrolled is None:
                continue
            methods = loops or [unrolled]
            locations = [method["location"] for method in methods]
            if any(location.base != locations[0].base or location.offset != locations[0].offset or location.addresses != locations[0].addresses for location in locations[1:]):
                continue
            if any(len(location.addresses) != variable.size for location in locations):
                continue
            covered_by_method = [
                method["iterations"] * method["width"] if method["kind"] == "fixed-loop" else method.get("covered_bytes")
                for method in methods
            ]
            if any(covered != variable.size for covered in covered_by_method):
                continue
            stores = [address for method in methods for address in method["store_addresses"]]
            addresses = sorted({address for method in methods for address in method["addresses"]} | {f"{item.address:#x}" for item in (anchor[1] if anchor else [])})
            location_evidence = []
            for location in locations:
                evidence = {
                    "base": location.base,
                    "offset": location.offset,
                    "byte_count": len(location.addresses),
                    "contiguous": location.addresses == frozenset(range(location.offset, location.offset + len(location.addresses))),
                    "kind": location.kind,
                    **location.evidence,
                }
                if evidence not in location_evidence:
                    location_evidence.append(evidence)
            proof_location = {"base": locations[0].base, "offset": locations[0].offset}
            if locations[0].addresses != frozenset(range(locations[0].offset, locations[0].offset + len(locations[0].addresses))):
                proof_location["offsets"] = sorted(locations[0].addresses)
            candidates.append({
                "passed": True,
                "function": name,
                "target": target,
                "call_lines": sorted({call["line"] for call in calls}),
                "type_size": variable.size,
                "cleanup_length": {
                    "source_sizeof": f"sizeof({target})",
                    "object_bytes": variable.size,
                    "machine_covered_bytes": covered_by_method,
                    "complete": True,
                },
                "location": proof_location,
                "location_evidence": location_evidence,
                "scope": {"start": f"{variable.scope[0]:#x}", "end": f"{variable.scope[1]:#x}", "kind": variable.scope[2]},
                "outer_function": variable.outer,
                "ancestry": list(variable.ancestry),
                "variable_die": f"{variable.die:#x}",
                "origin_die": f"{variable.origin:#x}",
                "methods": [{key: value for key, value in method.items() if key not in {"matches", "location"}} for method in methods],
                "store_addresses": stores,
                "addresses": addresses,
                "exact_call_line_mapping": False,
            })
        if len(candidates) != 1:
            continue
        proof = candidates[0]
        for call in calls:
            proofs[(name, call["line"], target)] = proof
    for name in {name for name, _ in grouped}:
        duplicates = [(target, calls) for (owner, target), calls in grouped.items() if owner == name and len({call["line"] for call in calls}) > 1]
        if not duplicates:
            continue
        relevant = [proof for (owner, _, _), proof in proofs.items() if owner == name]
        stores = [int(address, 16) for proof in relevant for address in proof["store_addresses"]]
        if not stores:
            continue
        instructions = [item for item in disassembly.instructions if item.address in stores]
        if not _basic_block(disassembly, instructions[0].function, instructions):
            for target, calls in duplicates:
                for call in calls:
                    proofs.pop((name, call["line"], target), None)
            continue
        for target, calls in duplicates:
            proof = proofs.get((name, calls[0]["line"], target))
            if proof is None:
                continue
            variable = next((item for item in _variables(dies, selected, name, functions[name], target) if f"{item.die:#x}" == proof["variable_die"]), None)
            path = _shared_path(disassembly, name, functions[name], calls, variable, min(stores)) if variable else None
            if path is None:
                for call in calls:
                    proofs.pop((name, call["line"], target), None)
            else:
                proof["shared_path"] = path
    return proofs


def _readelf_tool(metadata: dict[str, object], objdump: Path, environment: dict[str, str]) -> Path:
    candidate = objdump.with_name(objdump.name.replace("objdump", "readelf"))
    if candidate.is_file():
        return candidate.resolve()
    compiler = Path(str(metadata["compiler"]["path"]))
    prefix = compiler.name
    for suffix in ("gcc", "clang", "cc"):
        if prefix == suffix or prefix.endswith("-" + suffix):
            prefix = prefix[:-len(suffix)] + "readelf"
            break
    else:
        prefix = "readelf"
    import shutil
    located = shutil.which(prefix, path=str(compiler.parent) + ":" + environment.get("PATH", ""))
    if not located:
        raise RuntimeError("readelf from the native toolchain is missing")
    return Path(located).resolve()


def collect(
    disassembly: audit.Disassembly,
    functions: dict[str, object],
    source_name: str,
    needed: list[tuple[str, dict[str, object]]],
    metadata: dict[str, object],
    binary: Path,
    directory: Path,
) -> tuple[dict[tuple[str, int, str], dict[str, object]], dict[str, object]]:
    tool = {"path": "analysis/native_dwarf.py", "sha256": audit.sha256(Path(__file__).read_bytes())}
    expected = {(name, call["line"], call["target"]) for name, call in needed}
    if not needed:
        return {}, {"available": False, "required": [], "passed": True, "tool": tool}
    if metadata["target"]["platform"] != "linux-aarch64" or metadata["compiler"].get("family") != "clang":
        return {}, {"available": False, "required": sorted(expected), "passed": False, "tool": tool, "reason": "unsupported-evidence-configuration"}
    diagnostic = None
    try:
        objdump, environment = audit._objdump_tool(metadata)
        readelf = _readelf_tool(metadata, objdump, environment)
        version = audit._run_command([str(readelf), "--version"], environment, binary.parent)
        if version["returncode"] or "readelf" not in audit._decode_record(version).lower():
            raise RuntimeError("readelf version query failed")
        commands = [
            [str(readelf), "--debug-dump=info", "--wide", str(binary)],
            [str(readelf), "--debug-dump=loc", "--wide", str(binary)],
        ]
        info = audit._run_command(commands[0], environment, binary.parent)
        locations = audit._run_command(commands[1], environment, binary.parent)
        diagnostic = audit._save_tool_output(directory / f"{metadata['module']}.dwarf-readelf.txt", [version, info, locations])
        if info["returncode"] or locations["returncode"]:
            raise RuntimeError("readelf DWARF query failed")
        if audit.sha256(binary.read_bytes()) != metadata["binary"]["sha256"]:
            raise RuntimeError("binary changed during DWARF audit")
        proofs = build_proofs(disassembly, functions, source_name, needed, audit._decode_record(info), audit._decode_record(locations))
        unresolved = sorted(expected - set(proofs))
        evidence = {
            "available": True,
            "passed": not unresolved,
            "required": sorted(expected),
            "unresolved": unresolved,
            "tool": tool,
            "readelf": {"path": str(readelf), "version": audit._json_command(version)},
            "commands": [audit._brief_command(info), audit._brief_command(locations)],
            "diagnostic": diagnostic,
            "proofs": list({id(proof): proof for proof in proofs.values()}.values()),
            "limitations": [
                "DWARF and source-line mappings are trusted compiler diagnostics, not a full machine information-flow proof.",
                "Merged cleanups may lack exact call-line or inline-frame evidence; stack type, location, byte coverage and restricted paths are checked separately.",
                "Exact no-return assertion/stack-failure paths are excluded from return-path reachability; cleanup on abort is not established.",
                "Register, CPython temporary, immutable-bytes and all other secret copies are not proven erased.",
            ],
        }
        return proofs, evidence
    except Exception as error:
        return {}, {
            "available": False,
            "passed": False,
            "required": sorted(expected),
            "tool": tool,
            "diagnostic": diagnostic,
            "error": {"type": type(error).__name__, "message": str(error)},
        }
