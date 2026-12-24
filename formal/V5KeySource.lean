import V5DecodedGame
import PKEWitness

/-! Build-time checks for the restricted source fragments. They verify
literal source membership and the choice of independent executable reader.
They do not implement the C preprocessor or the Python interpreter. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

namespace Binary

def unpackLines : List String := [
  "static void unpack_poly12(Poly output, const uint8_t input[POLY_BYTES])",
  "{",
  "    uint32_t index;",
  "",
  "    for (index = 0; index < N; index += 2u) {",
  "        const uint8_t *packed = input + (index / 2u) * 3u;",
  "        output[index] = (uint16_t)(",
  "            (uint32_t)packed[0] | ((uint32_t)(packed[1] & 0x0fu) << 8)",
  "        );",
  "        output[index + 1u] = (uint16_t)(",
  "            (uint32_t)(packed[1] >> 4) | ((uint32_t)packed[2] << 4)",
  "        );",
  "    }",
  "}"]

def validateLines : List String := [
  "static int validate_packed12(const uint8_t *input, uint32_t polynomial_count)",
  "{",
  "    uint32_t invalid = 0;",
  "    uint32_t index;",
  "    uint32_t count = polynomial_count * (N / 2u);",
  "",
  "    for (index = 0; index < count; ++index) {",
  "        const uint8_t *packed = input + (size_t)index * 3u;",
  "        uint32_t first = (uint32_t)packed[0] |",
  "            ((uint32_t)(packed[1] & 0x0fu) << 8);",
  "        uint32_t second = (uint32_t)(packed[1] >> 4) |",
  "            ((uint32_t)packed[2] << 4);",
  "        invalid |= (uint32_t)(first >= Q) | (uint32_t)(second >= Q);",
  "    }",
  "    return invalid == 0u;",
  "}"]

def unpack_coefficientsLines : List String := [
  "def unpack_coefficients(data: bytes, width: int, count: int) -> list[int]:",
  "    if not 1 <= width <= 16:",
  "        raise ValueError(\"unsupported coefficient width\")",
  "    if count < 0 or count * width % 8:",
  "        raise ValueError(\"coefficient count must be byte aligned\")",
  "    if len(data) != count * width // 8:",
  "        raise ValueError(\"incorrect packed coefficient length\")",
  "    accumulator = 0",
  "    bit_count = 0",
  "    offset = 0",
  "    values = []",
  "    for _ in range(count):",
  "        while bit_count < width:",
  "            accumulator |= data[offset] << bit_count",
  "            offset += 1",
  "            bit_count += 8",
  "        values.append(accumulator & ((1 << width) - 1))",
  "        accumulator >>= width",
  "        bit_count -= width",
  "    if offset != len(data) or accumulator or bit_count:",
  "        raise AssertionError(\"non-canonical packed input\")",
  "    return values"]

def unpack_vectorLines : List String := [
  "def _unpack_vector(data: bytes) -> list[list[list[int]]]:",
  "    if len(data) != POLY_VECTOR_BYTES:",
  "        raise ValueError(\"incorrect polynomial vector length\")",
  "    values = unpack_coefficients(data, 12, K * LAYERS * N)",
  "    if any(value >= Q for value in values):",
  "        raise ValueError(\"public or secret polynomial coefficient is out of range\")",
  "    return [",
  "        [",
  "            values[(layer * K + row) * N:(layer * K + row + 1) * N]",
  "            for row in range(K)",
  "        ]",
  "        for layer in range(LAYERS)",
  "    ]"]

def decapsLines : List String := [
  "def decaps(dk: bytes, ciphertext: bytes) -> bytes:",
  "    _validate_dk(dk)",
  "    _validate_ciphertext(ciphertext)",
  "    secret = dk[:SECRET_BYTES]",
  "    ek = dk[SECRET_BYTES:EK_HASH_OFFSET]",
  "    ek_hash = dk[EK_HASH_OFFSET:EK_HASH_OFFSET + 32]",
  "    z = dk[EK_HASH_OFFSET + 32:]",
  "    if not hmac.compare_digest(ek_hash, _key_hash(ek)):",
  "        raise ValueError(\"invalid v0.5 decapsulation key hash\")",
  "    message = pke.decrypt(secret, ciphertext)",
  "    coins = pke.derive_coins(ek_hash, message)",
  "    regenerated = pke.encrypt(ek, message, coins)",
  "    match = int(hmac.compare_digest(regenerated, ciphertext))",
  "    valid = _derive_key(message, ciphertext)",
  "    reject = _reject(z, ciphertext)",
  "    return pke.select_key(valid, reject, match)"]

def sourceLines (unit : String) := (unit.replace "\r\n" "\n").splitOn "\n"

def recognizes (fragment unit : List String) :=
  VCB.Lift.locate fragment unit &&
    unit.count (fragment.headD "") == 1

theorem recognized_part (fragment unit : List String) (h : recognizes fragment unit) :
    (∃ pre post, unit = pre ++ fragment ++ post) ∧ unit.count (fragment.headD "") = 1 := by
  have ht := Bool.and_eq_true_iff.mp h
  exact ⟨VCB.Lift.locate_sound _ _ ht.1,eq_of_beq ht.2⟩

def fragments (native : Bool) :=
  if native then (validateLines,unpackLines) else (unpack_coefficientsLines,unpack_vectorLines)

def extractReader (native : Bool) (first second : List String) : Option Reader :=
  let parts := fragments native
  if recognizes parts.1 first && recognizes parts.2 second then some (reader native) else none

theorem extract_reader_sound (native : Bool) (first second : List String) (r : Reader)
    (h : extractReader native first second = some r) :
    (∃ pre post, first = pre ++ (fragments native).1 ++ post) ∧
    (∃ pre post, second = pre ++ (fragments native).2 ++ post) ∧
    ∀ xs, r xs = columns.get xs := by
  simp only [extractReader] at h
  split at h
  · rename_i ok
    have ht := Bool.and_eq_true_iff.mp ok
    cases h
    exact ⟨(recognized_part _ _ ht.1).1,(recognized_part _ _ ht.2).1,
      fun xs => congrFun (reader_eq native) xs⟩
  · contradiction

def checkReaders (c codec py api : String) : Bool :=
  let lines := sourceLines c
  (extractReader true lines lines).isSome &&
  (extractReader false (sourceLines codec) (sourceLines py)).isSome &&
  recognizes decapsLines (sourceLines api) &&
  ["#define N 256u","#define Q 3329u","#define K 4u","#define LAYERS 84u",
   "#define POLY_BYTES 384u","#define POLY_VECTOR_BYTES 129024u",
   "typedef uint16_t Poly[N];"].all (fun l => lines.count l == 1)

#guard checkReaders (include_str "../src/vcb_kem/_pke_native.c")
  (include_str "../src/vcb_kem/codec.py") (include_str "../src/vcb_kem/pke.py")
  (include_str "../src/vcb_kem/pure_public_v5.py")

#guard !(recognizes (["a","b"] : List String) ["a","b","a","b"])
#guard !(recognizes (["a","b"] : List String) ["a","c"])

/-- Replay both table implementations on the byte record. The digest for
the valid public key must exist in the freshly evaluated sponge cache. -/
def checkTables (h : Hash) (raw : ByteArray) : IO Unit := do
  unless raw.size == 388936 do throw (IO.userError "unexpected byte record size")
  let ek := (raw.extract 0 129056).data.toList
  let dk := (raw.extract 129056 (129056+258176)).data.toList
  let bad := [255,255,255] ++ ek.drop 3
  let last := ek.take 129021 ++ [0,16,208] ++ ek.drop 129024
  for native in [true,false] do
    let some key := publicLoad native ek | throw (IO.userError "decoder rejected public key")
    let some secret := privateLoad native h dk | throw (IO.userError "decoder rejected private key")
    unless pub.put key == ek && priv.put secret == dk do
      throw (IO.userError "decoded key byte mismatch")
    unless (publicLoad native bad).isNone && (publicLoad native last).isNone &&
        (reader native (ek.take 129023)).isNone &&
        (privateLoad native h ([255,255,255] ++ dk.drop 3)).isNone do
      throw (IO.userError "malformed table accepted")

def runDecoded (file : _root_.System.FilePath) (x : Stream) (h : Hash)
    (d : Word) (z : ZSeed) (m : Word) : IO Unit := do
  runBytes file x h d z m
  checkTables h (← IO.FS.readBinFile file)

end Binary
end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.Binary.recognized_part
#print axioms VCB.QGame.Joint.V5.Loop.Binary.extract_reader_sound
