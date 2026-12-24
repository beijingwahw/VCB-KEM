import V5Dynamic
import Mathlib.Algebra.BigOperators.Fin

/-! Exact law of a finite prefix of independent 12-bit candidates.
An unsuccessful prefix contributes zero. No normalization by a
possibly zero success probability and no random-SHAKE assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5
open VCB.V5Wire Finset

abbrev Candidate := Fin 4096

def expectation (n : ℕ) (k : ℕ) (f : List ℕ → ℝ) :=
  avg fun a : Fin k → Candidate =>
    let good := ((List.ofFn a).map Fin.val).filter (· < 3329)
    if n ≤ good.length then f (good.take n) else 0

def uniformWords (n : ℕ) (f : List ℕ → ℝ) :=
  avg fun a : Fin n → R => f ((List.ofFn a).map Fin.val)

def completion : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _+1 => 0
  | k+1, n+1 => 3329/4096 * completion k n + 767/4096 * completion k (n+1)

theorem uncons_mean {A : Type} [Fintype A] (k : ℕ) (f : List A → ℝ) :
    avg (fun a : Fin (k+1) → A => f (List.ofFn a)) =
    avg (fun x : A => avg fun a : Fin k → A => f (x :: List.ofFn a)) := by
  let e := Fin.consEquiv (n:=k) (fun _ => A)
  rw [avg_joint, avg, avg, ← Equiv.sum_comp e, ← Fintype.card_congr e]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp [List.ofFn_succ,e]

theorem candidate_mean (f : Candidate → ℝ) :
    avg f = 3329/4096 * avg (fun i : R => f (i.castAdd 767)) +
      767/4096 * avg (fun j : Fin 767 => f (j.natAdd 3329)) := by
  unfold avg
  rw [Fin.sum_univ_add (a:=3329) (b:=767)]
  simp only [Fintype.card_fin,Nat.cast_ofNat]
  ring

theorem uniform_step (n : ℕ) (f : List ℕ → ℝ) :
    uniformWords (n+1) f = avg (fun i : R => uniformWords n (fun xs => f (i.val::xs))) :=
  uncons_mean n (fun xs : List R => f (xs.map Fin.val))

theorem prefix_step (n k : ℕ) (f : List ℕ → ℝ) :
    expectation (n+1) (k+1) f =
      3329/4096 * avg (fun i : R => expectation n k (fun xs => f (i.val::xs))) +
      767/4096 * expectation (n+1) k f := by
  let score := fun xs : List Candidate =>
    let ys := (xs.map Fin.val).filter (· < 3329)
    if n+1 ≤ ys.length then f (ys.take (n+1)) else 0
  have accept (i : R) (xs : List Candidate) :
      score (i.castAdd 767 :: xs) =
      let ys := (xs.map Fin.val).filter (· < 3329)
      if n ≤ ys.length then f (i.val :: ys.take n) else 0 := by
    simp [score,i.isLt]
  have rejectWord (j : Fin 767) (xs : List Candidate) :
      score (j.natAdd 3329 :: xs) = score xs := by
    simp [score]
  change avg (fun a : Fin (k+1) → Candidate => score (List.ofFn a)) = _
  rw [uncons_mean,candidate_mean]
  simp only [accept,rejectWord,avg_const]
  rfl

theorem rejection_law (k n : ℕ) (f : List ℕ → ℝ) :
    expectation n k f = completion k n * uniformWords n f := by
  induction k generalizing n f with
  | zero =>
    cases n with
    | zero => simp [expectation,uniformWords,completion,avg_const]
    | succ n => simp [expectation,completion,avg_const]
  | succ k ih =>
    cases n with
    | zero => simp [expectation,uniformWords,completion,avg_const]
    | succ n =>
      rw [prefix_step,completion]
      simp_rw [ih,uniform_step n]
      rw [avg_scale]
      ring

theorem completion_exact (n k : ℕ) :
    expectation n k (fun _ => 1) = completion k n := by
  rw [rejection_law]
  simp [uniformWords,avg_const]

theorem conditional_poly (k : ℕ) (f : Poly → ℝ) :
    expectation 256 k (fun xs => f (takePoly xs)) =
      completion k 256 * avg f := by
  rw [rejection_law]
  have good (v : Poly) : takePoly ((List.ofFn v).map Fin.val) = v := by
    funext i
    apply Fin.ext
    simp only [takePoly,field,List.getElem?_map,List.getElem?_ofFn,dif_pos i.isLt]
    exact Nat.mod_eq_of_lt (v i).isLt
  simp only [uniformWords,good]

end VCB.QGame.Joint.V5
end

#print axioms VCB.QGame.Joint.V5.uncons_mean
#print axioms VCB.QGame.Joint.V5.candidate_mean
#print axioms VCB.QGame.Joint.V5.uniform_step
#print axioms VCB.QGame.Joint.V5.prefix_step
#print axioms VCB.QGame.Joint.V5.rejection_law
#print axioms VCB.QGame.Joint.V5.completion_exact
#print axioms VCB.QGame.Joint.V5.conditional_poly
