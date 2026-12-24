import BCH

/-! A closed, line-oriented language for the two GF kernels. The checker reads
the actual translation units independently of the Python extractor. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace VCB.BCH.Source

inductive Op where
  | beginLoop | accum | shr | shl | reduce | finishLoop
  deriving DecidableEq
open Op

def cLines : Op → List String
  | .beginLoop => ["static uint8_t gf_multiply(uint8_t left_operand, uint8_t right_operand)",
      "{",
      "    uint32_t left = left_operand;",
      "    uint32_t right = right_operand;",
      "    uint32_t result = 0;",
      "    uint32_t round;",
      "",
      "    for (round = 0; round < 8u; ++round) {"]
  | .accum => ["        result = ct_select32(",
      "            result ^ left, result, ct_mask(right & 1u)",
      "        );"]
  | .shr => ["        right >>= 1;"]
  | .shl => ["        left <<= 1;"]
  | .reduce => ["        left = ct_select32(",
      "            left ^ 0x11du, left, ct_mask((left >> 8) & 1u)",
      "        );"]
  | .finishLoop => ["    }",
      "    return (uint8_t)(result & 0xffu);",
      "}"]

def pyLines : Op → List String
  | .beginLoop => ["def _gf_multiply(left: int, right: int) -> int:",
      "    result = 0",
      "    for _ in range(8):"]
  | .accum => ["        result ^= left & -(right & 1)"]
  | .shr => ["        right >>= 1"]
  | .shl => ["        left <<= 1"]
  | .reduce => ["        left ^= params.GF_POLYNOMIAL & -((left >> 8) & 1)"]
  | .finishLoop => ["    return result & 0xFF"]

def lines (native : Bool) := if native then cLines else pyLines
def body := [accum,shr,shl,reduce]
def program := beginLoop :: body ++ [finishLoop]

def consume (native : Bool) : List Op → List String → Option (List Op)
  | [], src => if src = [] then some [] else none
  | op :: rest, src =>
    let part := lines native op
    if src.take part.length = part then
      (consume native rest (src.drop part.length)).map (op :: ·)
    else none

theorem parse_iff (native : Bool) (grammar : List Op) (src : List String) (out : List Op) :
    consume native grammar src = some out ↔
      out = grammar ∧ src = grammar.flatMap (lines native) := by
  induction grammar generalizing src out with
  | nil =>
    cases src <;> simp [consume,eq_comm]
  | cons op rest ih =>
    let part := lines native op
    constructor
    · intro h
      rw [consume] at h
      split at h
      · rename_i hp
        obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl,e⟩ := (ih _ _).mp hv
        rw [List.flatMap_cons,← hp,← e]
        simp
      · contradiction
    · rintro ⟨rfl,rfl⟩
      simp only [consume,List.flatMap_cons,List.take_left,List.drop_left]
      rw [(ih _ rest).mpr ⟨rfl,rfl⟩]
      rfl

abbrev Reg := W × W × W

def exec (native : Bool) (s : Reg) : Op → Reg
  | .accum =>
    let (x,y,a) := s
    (x,y,if native then select ((y &&& 1#32) == 1#32) (a ^^^ x) a
         else a ^^^ (x &&& (0#32 - (y &&& 1#32))))
  | .shr => (s.1,s.2.1 >>> 1,s.2.2)
  | .shl => (s.1 <<< 1,s.2)
  | .reduce =>
    let t := s.1
    ((if native then select (((t >>> 8) &&& 1#32) == 1#32) (t ^^^ 285#32) t
      else t ^^^ (285#32 &&& (0#32 - ((t >>> 8) &&& 1#32)))),s.2)
  | _ => s

def interpret (native : Bool) (ops : List Op) (s : Reg) : Nat → W
  | 0 => s.2.2
  | n+1 => interpret native ops (ops.foldl (exec native) s) n

theorem lower (native : Bool) (s : Reg) (n : Nat) :
    interpret native program s n = registerLoop native s.1 s.2.1 s.2.2 n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [interpret,ih,registerLoop]
    cases native <;> rfl

theorem extraction_sound (native : Bool) (src : List String) (out : List Op)
    (accepted : consume native program src = some out) (x y : B) :
    src = program.flatMap (lines native) ∧
    (interpret native out (x.setWidth 32,y.setWidth 32,0) 8).setWidth 8 = mul x y := by
  obtain ⟨rfl,h⟩ := (parse_iff _ _ _ _).mp accepted
  exact ⟨h, by rw [lower]; exact source_product native x y⟩

def unique (unit fragment : String) :=
  (unit.splitOn ("\n" ++ fragment ++ "\n")).length == 2

def kernel (native : Bool) := String.intercalate "\n" (program.flatMap (lines native))

def nativeFragments : List String := [kernel true,
  "static uint32_t ct_mask(uint32_t bit)\n{\n    return 0u - bit;\n}",
  "VCB_NOINLINE static uint32_t ct_select32(\n    uint32_t left,\n    uint32_t right,\n    uint32_t mask\n)\n{\n    uint32_t result = (left & mask) | (right & ~mask);\n    secure_zero(&left, sizeof(left));\n    secure_zero(&right, sizeof(right));\n    secure_zero(&mask, sizeof(mask));\n    return result;\n}",
  "VCB_NOINLINE static uint8_t ct_select8(uint8_t left, uint8_t right, uint32_t mask)\n{\n    uint8_t result = (uint8_t)((left & mask) | (right & ~mask));\n    secure_zero(&left, sizeof(left));\n    secure_zero(&right, sizeof(right));\n    secure_zero(&mask, sizeof(mask));\n    return result;\n}",
  "    memcpy(corrected, full, BCH_N);\n    correction_mask = ct_mask(has_error);\n    for (index = 0; index < BCH_N; ++index) {\n        corrected[BCH_N - 1u - index] = ct_select8(\n            (uint8_t)(corrected[BCH_N - 1u - index] ^ root_flags[index]),\n            corrected[BCH_N - 1u - index], correction_mask\n        );\n    }",
  "    memset(full, 0, 3);\n    memcpy(full + 3, received, BCH_SHORTENED_N);",
  "static uint32_t ct_nonzero(uint32_t value)\n{\n    return (value | (0u - value)) >> 31;\n}",
  "        root_flags[location] = (uint8_t)(1u ^ ct_nonzero(value));",
  "#define BCH_N 255u",
  "#define BCH_SHORTENED_N 252u"]

def width (native : Bool) := (program.flatMap (lines native)).length

def scan (native : Bool) : List String → Option (List Op)
  | [] => none
  | line :: tail =>
    match consume native program ((line :: tail).take (width native)) with
    | some out => some out
    | none => scan native tail

theorem scan_sound (native : Bool) (unit : List String) (out : List Op)
    (ok : scan native unit = some out) (x y : B) :
    (∃ pre post, unit = pre ++ program.flatMap (lines native) ++ post) ∧
    (interpret native out (x.setWidth 32,y.setWidth 32,0) 8).setWidth 8 = mul x y := by
  induction unit with
  | nil => contradiction
  | cons line tail ih =>
    rw [scan] at ok
    split at ok
    · rename_i v h
      cases ok
      obtain ⟨e,sem⟩ := extraction_sound _ _ _ h x y
      refine ⟨⟨[],(line :: tail).drop (width native),?_⟩,sem⟩
      rw [List.nil_append,← e,List.take_append_drop]
    · obtain ⟨⟨pre,post,h⟩,sem⟩ := ih ok
      exact ⟨⟨line::pre,post,by rw [h]; rfl⟩,sem⟩

def checkUnit (unit : String) :=
  let src := unit.replace "\r\n" "\n"
  nativeFragments.all (unique src) && (scan true (src.splitOn "\n")).isSome

def pythonUnit (unit : String) :=
  let src := unit.replace "\r\n" "\n"
  unique src (kernel false) && (scan false (src.splitOn "\n")).isSome

#guard checkUnit (include_str "../src/vcb_kem/_pke_native.c")
#guard checkUnit (include_str "../src/vcb_kem/_bch_native.c")
#guard pythonUnit (include_str "../src/vcb_kem/bch.py")
#guard unique ((include_str "../src/vcb_kem/params.py").replace "\r\n" "\n") "GF_POLYNOMIAL = 0x11D"

end VCB.BCH.Source

#print axioms VCB.BCH.Source.parse_iff
#print axioms VCB.BCH.Source.lower
#print axioms VCB.BCH.Source.extraction_sound
#print axioms VCB.BCH.Source.scan_sound
