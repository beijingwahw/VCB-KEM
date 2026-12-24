import V5Uniform

/-! Keep all 25 lanes in a strict grid when executing a prefix. Decoding
this representation commutes with every three-byte read and store. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire


abbrev Packed := Grid × ℕ
def cursor (c : Packed) : Cursor := (grid c.1,c.2)

def packedNext (c : Packed) : UInt8 × Packed :=
  if c.2 = 136 then
    let g := constants.foldl Keccak.step c.1
    (readByte (grid g) 0,g,1)
  else (readByte (grid c.1) c.2,c.1,c.2+1)

theorem packed_next (c : Packed) :
    C.cNext (cursor c) = ((packedNext c).1, cursor (packedNext c).2) := by
  rw [C.cNext_eq]
  simp only [nextByte,cursor,packedNext,Keccak.permute,C.freeze_grid]
  split <;> rfl

def packedRead (c : Packed) : ℕ → Bytes × Packed
  | 0 => ([],c)
  | n+1 =>
    let v := packedNext c
    let r := packedRead v.2 n
    (v.1 :: r.1,r.2)

theorem packed_read (c : Packed) (n : ℕ) :
    C.cRead (cursor c) n = ((packedRead c n).1,cursor (packedRead c n).2) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [packedRead,C.cRead,packed_next,ih]

def packedStart (xs : List Bytes) (b : Fin 256 → UInt16) : Packed × Out :=
  ((constants.foldl Keccak.step (absorb (freeze Keccak.initial) 31 xs.flatten),0),⟨0,b⟩)

def packedStep (s : Packed × Out) : Packed × Out :=
  if s.2.used < 256 then
    let r := packedRead s.1 3
    match r.1 with
    | [a,b,c] => (r.2, store16 (store16 s.2 (low12 a b)) (high12 b c))
    | _ => s
  else s

def unpack (s : Packed × Out) : Cursor × Out := (cursor s.1,s.2)

theorem packed_step (s : Packed × Out) :
    unpack (packedStep s) = cStep (unpack s) := by
  simp only [cStep,unpack,packed_read,packedStep]
  split
  · split <;> split <;> first | rfl | contradiction | grind
  · rfl

theorem packed_prefix (xs : List Bytes) (b : Fin 256 → UInt16) (n : ℕ) :
    unpack (packedStep^[n] (packedStart xs b)) = cStep^[n] (beginC xs b) := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply,begin_eq,origin,Keccak.permute,C.freeze_grid]; rfl
  | succ n ih => rw [Function.iterate_succ_apply',packed_step,ih,Function.iterate_succ_apply']

/-- Bounded replay for fixtures known to finish in their first 768 bytes.
The universal liveness proof and production loops have no such cutoff. -/
def runSampler (input output : System.FilePath) : IO Unit := do
  let lines ← IO.FS.lines input
  let mut raw := ByteArray.empty
  for line in lines do
    let seed := parseBytes line
    unless seed.length == 32 do throw (IO.userError "invalid matrix seed")
    let d := toWord seed
    for i in List.finRange 4 do
      for j in List.finRange 4 do
        let xs := parts d i j
        let m := xs.flatten
        let mut c := packedStart xs (fun _ => 65535)
        let mut py := pyStart m
        let mut steps := 0
        for _ in [:256] do
          if c.2.used == 256 then break
          c := packedStep c
          steps := steps + 1
        for _ in [:256] do
          if py.values.length == 256 then break
          py := pythonStep m py
        unless c.2.used == 256 && py.values.length == 256 && py.offset == 3*steps do
          throw (IO.userError "inconsistent reads")
        raw := (raw.push steps.toUInt8).push (steps / 256).toUInt8
        for k in List.finRange 256 do
          let w := (c.2.buf k).toNat
          unless w == py.values[k.val]! do throw (IO.userError "coefficient mismatch")
          raw := (raw.push w.toUInt8).push (w / 256).toUInt8
  IO.FS.writeBinFile output raw

end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.packed_next
#print axioms VCB.QGame.Joint.V5.Loop.packed_read
#print axioms VCB.QGame.Joint.V5.Loop.packed_step
#print axioms VCB.QGame.Joint.V5.Loop.packed_prefix
