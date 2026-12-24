import BCHField

/-! Finite moment uniqueness and a dual root bound over the actual byte ring. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace VCB.BCH.Radius
open Finset

theorem moments {I : Type} [DecidableEq I] (s : Finset I) (x : I → F)
    (inj : ∀ i ∈ s, ∀ j ∈ s, x i = x j → i = j) (w : I → F)
    (h : ∀ k < s.card, ∑ i ∈ s, w i * x i ^ k = 0) :
    ∀ i ∈ s, w i = 0 := by
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert i s hi ih =>
    have sub (j) (hj : j ∈ s) : j ∈ insert i s := mem_insert_of_mem hj
    have h' (k) (hk : k < s.card) :
        ∑ j ∈ s, (w j * (x j - x i)) * x j ^ k = 0 := by
      have r : ∑ j ∈ insert i s, (w j * (x j - x i)) * x j ^ k = 0 := by
        calc
          _ = (∑ j ∈ insert i s, w j * x j ^ (k+1)) -
              x i * (∑ j ∈ insert i s, w j * x j ^ k) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro j _
                ring
          _ = 0 := by rw [h _ (by rw [card_insert_of_notMem hi]; omega),
            h _ (by rw [card_insert_of_notMem hi]; omega), mul_zero, sub_zero]
      simpa [sum_insert hi] using r
    have z := ih (fun j hj k hk => inj j (sub j hj) k (sub k hk))
      (fun j => w j * (x j - x i)) h'
    have zero (j) (hj : j ∈ s) : w j = 0 := by
      exact (mul_eq_zero.mp (z j hj)).resolve_right (fun e =>
        hi ((inj j (sub j hj) i (mem_insert_self _ _) (sub_eq_zero.mp e)) ▸ hj))
    have base := h 0 (by rw [card_insert_of_notMem hi]; omega)
    rw [sum_insert hi, sum_eq_zero (fun j hj => by simp [zero j hj]),
      add_zero,pow_zero,_root_.mul_one] at base
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact base
    · exact zero _ hj

def eval (f : Nat → F) (n : Nat) (x : F) := ∑ i ∈ range n, f i * x^i

theorem root_bound (s : Finset Nat) (x : Nat → F)
    (inj : ∀ i ∈ s, ∀ j ∈ s, x i = x j → i = j)
    (f : Nat → F) (d : Nat) (one : f 0 = 1)
    (h : ∀ i ∈ s, eval f (d+1) (x i) = 0) : s.card ≤ d := by
  classical
  by_contra! hcard
  let V : (↥s → F) → Fin s.card → F := fun a j => ∑ i : ↥s, a i * (x i.val)^j.val
  have hi : Function.Injective V := by
    intro a b he
    have hz := moments (univ : Finset ↥s) (fun i => x i.val)
      (fun i _ j _ e => Subtype.ext (inj i i.property j j.property e)) (fun i => a i - b i)
      (by
        intro k hk
        have hk' : k < s.card := by simpa using hk
        simp only [sub_mul, sum_sub_distrib]
        exact sub_eq_zero.mpr (congrFun he ⟨k,hk'⟩))
    exact funext fun i => sub_eq_zero.mp (hz i (mem_univ _))
  have hv := ((Fintype.bijective_iff_injective_and_card V).mpr ⟨hi, by simp⟩).2
  obtain ⟨a,ha⟩ := hv (fun j => if j.val = 0 then 1 else 0)
  have co (j : Nat) (hj : j ∈ range (d+1)) :
      ∑ i : ↥s, a i * x i.val ^ j = if j = 0 then 1 else 0 :=
    congrFun ha ⟨j, by have := mem_range.mp hj; omega⟩
  have contra : (0 : F) = 1 := by
    calc
      _ = ∑ i : ↥s, a i * eval f (d+1) (x i.val) := by
        symm; apply sum_eq_zero; intro i _; rw [h _ i.property,mul_zero]
      _ = ∑ j ∈ range (d+1), f j * (∑ i : ↥s, a i * x i.val ^ j) := by
        simp only [eval, Finset.mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro i _
        ring
      _ = ∑ j ∈ range (d+1), f j * (if j = 0 then 1 else 0) := by
        exact sum_congr rfl fun j hj => by rw [co j hj]
      _ = 1 := by simp [mul_ite,one]
  exact zero_ne_one contra


def Bound (s : Finset Nat) := ∀ i ∈ s, i < 255
def coeff (a : Array B) (i : Nat) := F.mk (atB a i)
def poly (a : Array B) (z : F) := eval (coeff a) 33 z
def supported (a : Array B) (d : Nat) := ∀ j < 33, d < j → coeff a j = 0
def moment (s : Finset Nat) (n : Nat) (a : Array B) : F :=
  ∑ i ∈ s, X i ^ (n+1) * poly a (Y i)

theorem moment_zeros (s : Finset Nat) (hs : Bound s) (a : Array B) (d n : Nat)
    (len : d + s.card ≤ n) (van : ∀ k, d ≤ k → k < n → moment s k a = 0) :
    ∀ i ∈ s, poly a (Y i) = 0 := by
  have z := moments s X (fun i hi j hj h =>
    injective_exp (hs i hi) (hs j hj) (congrArg F.val h))
    (fun i => X i ^ (d+1) * poly a (Y i)) (by
      intro k hk
      rw [← van (d+k) (by omega) (by omega)]
      apply sum_congr rfl
      intro i _
      rw [show d+k+1 = d+1+k by omega,pow_add]
      ring)
  intro i hi
  exact (mul_eq_zero.mp (z i hi)).resolve_left (pow_ne_zero _ (X_ne i))

theorem trunc (a : Array B) (d : Nat) (hd : d ≤ 32) (ha : supported a d) (z : F) :
    poly a z = eval (coeff a) (d+1) z := by
  symm
  apply sum_subset (range_mono (by omega : d+1 ≤ 33))
  intro i hi hn
  rw [ha i (mem_range.mp hi) (by have := mt mem_range.mpr hn; omega)]
  simp

theorem root_card (s : Finset Nat) (hs : Bound s) (a : Array B) (d : Nat) (hd : d ≤ 32)
    (ha : supported a d) (one : coeff a 0 = 1) (z : ∀ i ∈ s, poly a (Y i) = 0) :
    s.card ≤ d := by
  apply root_bound s Y _ (coeff a) d one
  · intro i hi; rw [← trunc a d hd ha, z i hi]
  intro i hi j hj h
  have u := XY i (hs i hi)
  have v := XY j (hs j hj)
  rw [h] at u
  have hn : Y j ≠ 0 := X_ne _
  have he : X i = X j := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (by rw [sub_mul,u,v,sub_self] : (X i-X j)*Y j=0)).resolve_right hn
  exact injective_exp (hs _ hi) (hs _ hj) (congrArg F.val he)

end VCB.BCH.Radius

#print axioms VCB.BCH.Radius.moments
#print axioms VCB.BCH.Radius.root_bound
#print axioms VCB.BCH.Radius.moment_zeros
#print axioms VCB.BCH.Radius.root_card
