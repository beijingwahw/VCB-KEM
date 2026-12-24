import PKE
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod

/-! Public v0.5 byte boundary. u is row-major, v is block-major. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 16384
namespace VCB.V5Wire

abbrev R := Fin 3329
abbrev Poly := Fin 256 → R
abbrev Vec := Fin 4 → Poly
abbrev Columns := Fin 84 → Vec
abbrev Rows := Vec × (Fin 84 → Poly)
abbrev Levels := Fin 2 → Fin 84 → R
abbrev Wire := BitVec 12608

def signal (levels : Levels) : Rows :=
  (fun _ _ => 0, fun i j => if h : j.val < 2 then levels ⟨j.val,h⟩ i else 0)

def firstOf (v : Vec) : List (Fin 2048) := List.ofFn fun i : Fin 1024 =>
  let x := v ⟨i.val / 256, by omega⟩ ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
  ⟨pkeCompress x.val 11, pkeCompress11_bound x.val⟩

def first (r : Rows) := firstOf r.1

def second (r : Rows) : List (Fin 256) := List.ofFn fun i : Fin 168 =>
  let x := r.2 ⟨i.val % 84, Nat.mod_lt _ (by decide)⟩ ⟨i.val / 84, by omega⟩
  ⟨pkeCompress x.val 8, pkeCompress8_bound x.val⟩

def packed (r : Rows) := pkePack11Stream 0 0 (first r) ++ second r
def serialize (r : Rows) : Wire := BitVec.ofNat 12608 (pkeDigits (packed r))

theorem packed_length (r : Rows) : (packed r).length = 1576 := by
  have hx : (first r).length = 1024 := List.length_ofFn
  have hy : (second r).length = 168 := List.length_ofFn
  have h := (pkePack11_stream (first r) 0 0 (by decide) (by decide) (by rw [hx])).1
  rw [packed, List.length_append, hy]
  omega

theorem shift_first (r : Rows) (l : Levels) : first (r + signal l) = first r := by
  have eq : (r + signal l).1 = r.1 := by
    funext i j
    exact add_zero (r.1 i j)
  exact congrArg firstOf eq

theorem shift_second (r : Rows) (l : Levels) (i : Fin 84) (b : Fin 2) :
    (r + signal l).2 i ⟨b.val, by omega⟩ = r.2 i ⟨b.val, by omega⟩ + l b i := by
  simp [signal, b.isLt]

theorem compression_refines (x : R) :
    pkeCCompress x 11 = pkeCompress x.val 11 ∧
    pkeCCompress x 8 = pkeCompress x.val 8 :=
  ⟨pkeCompress_sound x 11 (by decide), pkeCompress_sound x 8 (by decide)⟩

end VCB.V5Wire

#print axioms VCB.V5Wire.packed_length
#print axioms VCB.V5Wire.shift_first
#print axioms VCB.V5Wire.shift_second
#print axioms VCB.V5Wire.compression_refines
