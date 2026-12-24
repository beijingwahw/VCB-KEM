import V5Keccak

/-! Byte-oriented SHAKE256 and SHA3-256. The shared 136-byte rate is
absorbed and squeezed in little-endian lanes. The final block is always
absorbed, including for messages of length divisible by the rate. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
namespace VCB.Keccak

def load (b : ℕ → UInt8) (j : ℕ) : Lane :=
  BitVec.ofNat 64 ((List.range 8).foldr (fun i n => (b (j+i)).toNat + 256*n) 0)

def inject (s : Grid) (b : ℕ → UInt8) : Grid :=
  freeze fun y x => grid s y x ^^^ load b (40*y.val + 8*x.val)

def initial : State := fun _ _ => 0

def pad (a : Array UInt8) (domain : UInt8) (i : ℕ) : UInt8 :=
  if i ≥ 136 then 0 else
    (if i = a.size then domain else a[i]?.getD 0) ^^^ (if i = 135 then 128 else 0)

/-- State immediately before the final permutation. -/
def absorb (s : Grid) (d : UInt8) (m : List UInt8) : Grid :=
  if m.length < 136 then inject s (pad m.toArray d)
  else
    let chunk := (m.take 136).toArray
    absorb (constants.foldl step (inject s fun i => chunk[i]?.getD 0)) d (m.drop 136)
termination_by m.length
decreasing_by simp; omega

def readByte (s : State) (i : ℕ) : UInt8 :=
  let y := Fin.ofNat 5 (i/40)
  let x := Fin.ofNat 5 (i/8)
  ((s y x).toNat >>> (8*(i%8))).toUInt8

def squeeze (s : Grid) (n : ℕ) : List UInt8 :=
  if n ≤ 136 then (List.range n).map (readByte (grid s))
  else (List.range 136).map (readByte (grid s)) ++ squeeze (constants.foldl step s) (n-136)
termination_by n
decreasing_by omega

def output (d : UInt8) (m : List UInt8) (n : ℕ) :=
  squeeze (constants.foldl step (absorb (freeze initial) d m)) n

def shake := output 31
def sha3 (m : List UInt8) := output 6 m 32

def byteAt (s : State) (k : ℕ) := readByte (permute^[k/136] s) (k%136)

theorem byte_shift (s : State) (k : ℕ) :
    byteAt s (136+k) = byteAt (permute s) k := by
  unfold byteAt
  rw [show (136+k)/136 = k/136+1 by omega,show (136+k)%136 = k%136 by omega,
    Function.iterate_succ_apply]

theorem short_block (s : Grid) (k : ℕ) (h : k ≤ 136) :
    (List.range k).map (readByte (grid s)) = (List.range k).map (byteAt (grid s)) := by
  apply List.map_congr_left
  intro j hj
  have lt := lt_of_lt_of_le (List.mem_range.mp hj) h
  simp [byteAt,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]

theorem squeeze_eq (s : Grid) (n : ℕ) :
    squeeze s n = (List.range n).map (byteAt (grid s)) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rw [squeeze]
    split
    · exact short_block _ _ (by assumption)
    · have a := List.range_add (n:=136) (m:=n-136)
      rw [Nat.add_sub_of_le (by omega : 136 ≤ n)] at a
      rw [a,List.map_append,List.map_map,short_block _ _ le_rfl,ih _ (by omega)]
      simp only [Function.comp_def,byte_shift,permute,steps_eq,grid_freeze]

theorem output_eq (d : UInt8) (m : List UInt8) (n : ℕ) :
    output d m n = (List.range n).map (byteAt (permute (grid (absorb (freeze initial) d m)))) := by
  simp only [output,squeeze_eq,permute,steps_eq,grid_freeze]

theorem output_length (d : UInt8) (m : List UInt8) (n : ℕ) :
    (output d m n).length = n := by simp [output_eq]

theorem output_take (d : UInt8) (m : List UInt8) (n l : ℕ) (h : n ≤ l) :
    (output d m l).take n = output d m n := by
  rw [output_eq,output_eq,← List.map_take,List.take_range,min_eq_left h]

theorem padding_zero (m : List UInt8) (hm : m.length < 64) :
    grid (absorb (freeze initial) 31 m) 1 3 = 0 := by
  have small : m.length < 136 := by omega
  rw [absorb,if_pos small,inject,grid_freeze,grid_freeze]
  have hp (i : ℕ) (lo : 64 ≤ i) (hi : i < 72) : pad m.toArray 31 i = 0 := by
    have a : m.toArray.size < i := by simp; omega
    simp [pad,show ¬i ≥ 136 by omega,show i ≠ m.length by omega,show i ≠ 135 by omega,
      Array.getElem?_eq_none a.le]
  have lane : load (pad m.toArray 31) 64 = 0 := by
    have all : ∀ xs : List ℕ, (∀ i ∈ xs, i < 8) →
        xs.foldr (fun i n => (pad m.toArray 31 (64+i)).toNat + 256*n) 0 = 0 := by
      intro xs
      induction xs with
      | nil => intro; rfl
      | cons i xs ih =>
        intro h
        rw [List.foldr_cons,ih (fun k hk => h k (List.mem_cons_of_mem _ hk)),
          hp _ (by omega) (by have := h i List.mem_cons_self; omega)]
        rfl
    unfold load
    rw [all _ (fun _ h => List.mem_range.mp h)]
    rfl
  change (0 : Lane) ^^^ load (pad m.toArray 31) 64 = 0
  rw [lane]
  rfl

theorem zero_bytes (s : State) (h : s 1 3 = 0) :
    readByte s 64 = 0 ∧ readByte s 65 = 0 ∧ readByte s 66 = 0 := by
  have z (k : ℕ) : ((s 1 3).toNat >>> k).toUInt8 = 0 := by simp [h]
  exact ⟨z 0,z 8,z 16⟩

end VCB.Keccak

#print axioms VCB.Keccak.byte_shift
#print axioms VCB.Keccak.short_block
#print axioms VCB.Keccak.squeeze_eq
#print axioms VCB.Keccak.output_eq
#print axioms VCB.Keccak.output_length
#print axioms VCB.Keccak.output_take
#print axioms VCB.Keccak.padding_zero
#print axioms VCB.Keccak.zero_bytes
