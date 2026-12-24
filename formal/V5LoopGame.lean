import V5PythonLoop

/-! The imperative lane and sampler models, joined to the concrete game.
This file quantifies over all initial coefficient buffers, not a KAT. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

def parts (rho : Word) (i j : Fin 4) : List Bytes :=
  [XOF.tag XOF.samplingDomain,[1],[65],bytes 32 rho.toNat,[i.val.toUInt8,j.val.toUInt8]]

theorem frame (rho : Word) (i j : Fin 4) :
    (parts rho i j).flatten = XOF.tag XOF.samplingDomain ++ matrixLabel rho i j := by
  simp [parts,matrixLabel]

theorem frame_short (rho : Word) (i j : Fin 4) : (parts rho i j).flatten.length < 64 := by
  rw [frame,matrix_frame_size]; decide

def count (rho : Word) (i j : Fin 4) :=
  Classical.choose (first_exists _ (frame_short rho i j))

theorem count_first (rho : Word) (i j : Fin 4) :
    first (parts rho i j).flatten (count rho i j) :=
  Classical.choose_spec (first_exists _ (frame_short rho i j))

abbrev Buffers := Fin 4 → Fin 4 → Fin 256 → UInt16

def cRow (b : Buffers) (rho : Word) (i j : Fin 4) :=
  (cStep^[count rho i j] (beginC (parts rho i j) (b i j))).2

def cMatrix (b : Buffers) (rho : Word) : Mat :=
  fun i j k => field (((cRow b rho i j).buf k).toNat)

theorem readback {o : Out} {xs : List ℕ} (h : matchesList o xs) (done : xs.length = 256) :
    (fun i => field ((o.buf i).toNat)) = takePoly xs := by
  funext i
  have lt : i.val < xs.length := done.symm ▸ i.isLt
  have e := List.getElem?_eq_getElem lt
  simp only [takePoly,e,Option.getD_some,h.2.2 i _ e]

theorem row_eq (b : Buffers) (rho : Word) (i j : Fin 4) :
    cMatrix b rho i j = takePoly (expected (parts rho i j).flatten (count rho i j)) := by
  have h := count_first rho i j
  exact readback (c_prefix _ (b i j) _ h.2).2 ((complete _ _).mpr h.1)

theorem refill_exists (rho : Word) (i j : Fin 4) :
    let n := count rho i j
    let m := (parts rho i j).flatten
    ∃ r, 3*n ≤ blockSize r ∧ (r = 0 ∨ blockSize (r-1) < 3*n) ∧
      (pythonStep m)^[n+r] (pyStart m) = pyAt m n r :=
  python_prefix _ _ (count_first rho i j).2

def refills (rho : Word) (i j : Fin 4) :=
  Classical.choose (refill_exists rho i j)

def pyRow (rho : Word) (i j : Fin 4) :=
  let m := (parts rho i j).flatten
  (pythonStep m)^[count rho i j + refills rho i j] (pyStart m)

def pyMatrix (rho : Word) : Mat := fun i j => takePoly (pyRow rho i j).values

theorem loops_agree (b : Buffers) (rho : Word) (i j : Fin 4) :
    let c := cRow b rho i j
    let p := pyRow rho i j
    c.used = 256 ∧ p.offset = 3*count rho i j ∧ p.values.length = 256 ∧
    matchesList c p.values ∧ pythonStep (parts rho i j).flatten p = p := by
  have h := count_first rho i j
  have ok := (c_prefix _ (b i j) _ h.2).2
  have full := (complete _ _).mpr h.1
  have ep : pyRow rho i j = pyAt (parts rho i j).flatten (count rho i j) (refills rho i j) :=
    (Classical.choose_spec (refill_exists rho i j)).2.2
  simp only [ep]
  refine ⟨ok.1.trans full,rfl,full,ok,?_⟩
  simp only [pythonStep,pyAt,full,lt_self_iff_false,if_false]

theorem matrix_agree (b : Buffers) (rho : Word) : cMatrix b rho = pyMatrix rho := by
  funext i j
  have h := loops_agree b rho i j
  exact readback h.2.2.2.1 h.2.2.1

theorem enough_prefix (rho : Word) (i j : Fin 4) {r : ℕ}
    (h : sufficient (sample shake) rho (blockSize r) = true) :
    3 * count rho i j ≤ blockSize r := by
  have s := (enough_iff _ _ _).mp h i j
  have z : 3*(blockSize r/3) = blockSize r :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (aligned r))
  have e : enough (parts rho i j).flatten (blockSize r / 3) := by
    unfold enough good
    rw [z,frame]
    exact s
  by_contra bad
  exact (count_first rho i j).2 _ (by omega : blockSize r/3 < count rho i j) e

theorem matrix_prefix (b : Buffers) (rho : Word) {r : ℕ}
    (s : sufficient (sample shake) rho (blockSize r) = true) :
    cMatrix b rho = fromPrefix (blockSize r) (sample shake) rho := by
  funext i j
  let k := count rho i j
  let m := (parts rho i j).flatten
  have matchGood : good m k = accepted (sample shake) rho (3*k) i j := by
    unfold m good
    rw [frame]; rfl
  have ok : 256 ≤ (good m k).length := (count_first rho i j).1
  obtain ⟨ys,tail⟩ := accepted_extends (sample_coherent coherent_shake) rho i j
    (show (3*k)%3 = 0 by omega) (enough_prefix rho i j s)
  rw [row_eq,matrix_at,tail,← matchGood,stable_prefix _ _ ok]
  funext l
  simp only [expected,takePoly,List.getElem?_take,if_pos l.isLt]
  rfl

theorem matrix_grow (b : Buffers) (rho : Word) {r : ℕ} {a : Mat}
    (h : grow (sample shake) rho r = some a) : cMatrix b rho = a := by
  rw [grow_eq (sample_coherent coherent_shake),checkedMatrix] at h
  split at h
  · rename_i ok
    exact (matrix_prefix b rho ok).trans (Option.some.inj h)
  · contradiction

def cHash : Hash := fun m => toWord (C.stream 6 m 32)

theorem cHash_eq : cHash = fixedHash := by
  funext m
  change toWord (C.stream 6 m 32) = _
  rw [C.stream_eq]
  rfl

theorem xof_eq : C.stream 31 = shake := C.stream_eq _

def cKey (b : Buffers) (d : Word) : Public :=
  keyFor (C.stream 31) cHash d (cMatrix b (derive cHash "rho" d))

def pyKey (d : Word) : Public :=
  keyFor shake fixedHash d (pyMatrix (derive fixedHash "rho" d))

theorem keys_eq (b : Buffers) (d : Word) :
    cKey b d = fixedKey d ∧ pyKey d = fixedKey d := by
  have h := key_success d
  unfold generated at h
  obtain ⟨a,ha,e⟩ := Option.map_eq_some_iff.mp h
  have m := matrix_grow b _ ha
  rw [cKey,pyKey,cHash_eq,xof_eq,← matrix_agree b,m]
  exact ⟨e,e⟩

def cProgram (b : Buffers) (d : Word) :=
  api (C.stream 31) cHash (cKey b d) (privateKey (C.stream 31) cHash d)
def pyProgram (d : Word) :=
  api shake fixedHash (pyKey d) (privateKey shake fixedHash d)

theorem programs_eq (b : Buffers) (d : Word) :
    cProgram b d = fixedProgram d ∧ pyProgram d = fixedProgram d := by
  rw [cProgram,pyProgram,(keys_eq b d).1,(keys_eq b d).2,xof_eq,cHash_eq]
  exact ⟨rfl,rfl⟩

theorem loop_bound {Z : Type} [Fintype Z] (b : Buffers) (p : Policy Z) (pre q : ℕ) :
    adaptiveAPI (C.stream 31) cHash (cKey b) p pre q =
      adaptiveAPI shake fixedHash pyKey p pre q ∧
    ∃ r, (∀ d, generated shake fixedHash d r = some (cKey b d)) ∧
      |adaptiveAPI (C.stream 31) cHash (cKey b) p pre q - 1/2| ≤
        total5 shake fixedHash (blockSize r) p pre q := by
  have h : cKey b = fixedKey := funext fun d => (keys_eq b d).1
  have k : pyKey = fixedKey := funext fun d => (keys_eq b d).2
  rw [xof_eq,cHash_eq,h,k]
  exact ⟨rfl,fixed_bound p pre q⟩

end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.frame
#print axioms VCB.QGame.Joint.V5.Loop.frame_short
#print axioms VCB.QGame.Joint.V5.Loop.count_first
#print axioms VCB.QGame.Joint.V5.Loop.readback
#print axioms VCB.QGame.Joint.V5.Loop.row_eq
#print axioms VCB.QGame.Joint.V5.Loop.refill_exists
#print axioms VCB.QGame.Joint.V5.Loop.loops_agree
#print axioms VCB.QGame.Joint.V5.Loop.matrix_agree
#print axioms VCB.QGame.Joint.V5.Loop.enough_prefix
#print axioms VCB.QGame.Joint.V5.Loop.matrix_prefix
#print axioms VCB.QGame.Joint.V5.Loop.matrix_grow
#print axioms VCB.QGame.Joint.V5.Loop.cHash_eq
#print axioms VCB.QGame.Joint.V5.Loop.xof_eq
#print axioms VCB.QGame.Joint.V5.Loop.keys_eq
#print axioms VCB.QGame.Joint.V5.Loop.programs_eq
#print axioms VCB.QGame.Joint.V5.Loop.loop_bound
