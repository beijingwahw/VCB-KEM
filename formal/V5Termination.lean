import V5Sponge
import V5End

/-! Termination for every matrix seed. Repetition of the padded state
is a finite mathematical witness, not a feasible runtime estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16384
namespace VCB.QGame.Joint.V5
open VCB.Keccak VCB.V5Wire

def fixedHash (m : Bytes) : Word := toWord (sha3 m)

theorem coherent_shake : Coherent shake :=
  ⟨output_length 31,output_take 31⟩

def emitted (m : Bytes) := byteAt (Keccak.permute (grid (absorb (freeze Keccak.initial) 31 m)))

theorem aligned_return (m : Bytes) (hm : m.length < 64) (n : ℕ) :
    ∃ k, n ≤ k ∧ emitted m (3*k) = 0 ∧ emitted m (3*k+1) = 0 ∧ emitted m (3*k+2) = 0 := by
  let s := grid (absorb (freeze Keccak.initial) 31 m)
  obtain ⟨p,hp,r⟩ := returns s
  let t := p * (n+1)
  have big : n+1 ≤ t := Nat.le_mul_of_pos_left _ hp
  have back : Keccak.permute^[3*t] s = s := by
    rw [show 3*t = p * (3*(n+1)) by unfold t; ac_rfl,Function.iterate_mul]
    exact Function.iterate_fixed r _
  have z := zero_bytes s (padding_zero m hm)
  let k := 136*t - 24
  have eq (u : ℕ) (hu : u ≤ 2) : emitted m (3*k+u) = readByte s (64+u) := by
    change readByte (Keccak.permute^[(3*k+u)/136] (Keccak.permute s)) ((3*k+u)%136) = _
    rw [← Function.iterate_succ_apply,show ((3*k+u)/136).succ = 3*t by unfold k; omega,
      show (3*k+u)%136 = 64+u by unfold k; omega,back]
  refine ⟨k,by unfold k; omega,?_,?_,?_⟩
  · exact (eq 0 (by decide)).trans z.1
  · exact (eq 1 (by decide)).trans z.2.1
  · exact (eq 2 (by decide)).trans z.2.2

def good (m : Bytes) (k : ℕ) :=
  (candidates (shake m (3*k))).filter (· < 3329)

theorem good_mono (m : Bytes) {k l : ℕ} (le : k ≤ l) : (good m k).length ≤ (good m l).length := by
  have a : shake m (3*l) = shake m (3*k) ++ (shake m (3*l)).drop (3*k) := by
    rw [← coherent_shake.extend m (3*k) (3*l) (by omega),List.take_append_drop]
  unfold good
  rw [a,triples_append _ _ (by rw [coherent_shake.size]; omega),List.filter_append,List.length_append]
  omega

theorem pair_growth (m : Bytes) (k : ℕ) (h : emitted m (3*k) = 0)
    (h1 : emitted m (3*k+1) = 0) (h2 : emitted m (3*k+2) = 0) :
    (good m (k+1)).length = (good m k).length + 2 := by
  have bytestream (n : ℕ) : shake m n = (List.range n).map (emitted m) := output_eq 31 m n
  have e : shake m (3*(k+1)) = shake m (3*k) ++ [0,0,0] := by
    rw [bytestream,bytestream,show 3*(k+1) = 3*k+3 by omega,
      List.range_succ,List.range_succ,List.range_succ]
    simp only [List.map_append,List.map_cons,List.map_nil,h,h1,h2,List.append_assoc]
    rfl
  unfold good
  rw [e,triples_append _ _ (by rw [coherent_shake.size]; omega),List.filter_append,List.length_append]
  rfl

theorem unbounded_accepted (m : Bytes) (hm : m.length < 64) (n : ℕ) :
    ∃ k, 2*n ≤ (good m k).length := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨k,hk,a,b,c⟩ := aligned_return m hm l
    have le := good_mono m hk
    refine ⟨k+1,?_⟩
    rw [pair_growth m k a b c]
    omega

theorem matrix_frame_size (rho : Word) (i j : Fin 4) :
    (XOF.tag XOF.samplingDomain ++ matrixLabel rho i j).length = 55 := by
  have e : (XOF.tag XOF.samplingDomain).length = 19 := by decide
  simp only [matrixLabel,bytes,List.length_append,List.length_ofFn,e,List.length_cons,List.length_nil]

theorem all_seeds (rho : Word) : Productive (sample shake) rho := by
  intro i j
  exact unbounded_accepted (XOF.tag XOF.samplingDomain ++ matrixLabel rho i j)
    (by rw [matrix_frame_size]; decide) 128

theorem matrix_total (rho : Word) :
    ∃ r a, grow (sample shake) rho r = some a ∧
      ∀ i j, let out := scanC (sample shake (matrixLabel rho i j) (blockSize r)) 256
             out.length = 256 ∧ takePoly out = a i j := by
  have hx := sample_coherent coherent_shake
  obtain ⟨r,a,h⟩ := (grow_terminates hx rho).mpr (all_seeds rho)
  exact ⟨r,a,h,grow_c_output hx rho h⟩

end VCB.QGame.Joint.V5

#print axioms VCB.QGame.Joint.V5.coherent_shake
#print axioms VCB.QGame.Joint.V5.aligned_return
#print axioms VCB.QGame.Joint.V5.good_mono
#print axioms VCB.QGame.Joint.V5.pair_growth
#print axioms VCB.QGame.Joint.V5.unbounded_accepted
#print axioms VCB.QGame.Joint.V5.matrix_frame_size
#print axioms VCB.QGame.Joint.V5.all_seeds
#print axioms VCB.QGame.Joint.V5.matrix_total
