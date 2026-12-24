import BCHMoments
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
namespace VCB.BCH.Radius
open Finset

/-- Register values after the 33 destination updates in the reference path. -/
def adjust (u : Locator) (d : B) : Array B :=
  Array.ofFn fun i : Fin 33 =>
    let delta := gathered u.shift i.val (fun j => mul (divide d u.prev) (atB u.old j)) 33
    if d ≠ 0 then atB u.loc i.val ^^^ delta else atB u.loc i.val

theorem adjusted (u : Locator) (d : B) (j : Nat) (hj : j < 33) :
    coeff (adjust u d) j = coeff u.loc j +
      if u.shift ≤ j then F.mk (divide d u.prev) * coeff u.old (j-u.shift) else 0 := by
  unfold coeff atB adjust
  rw [Array.getElem?_eq_getElem (by simp [hj])]
  simp only [Array.getElem_ofFn, Option.getD_some, gathered, show j < 33+u.shift by omega, and_true]
  by_cases hd : d = 0
  · subst d
    have dz : divide 0 u.prev = 0 := BCH.zero_mul _
    rw [if_neg (by simp),dz,wrap_zero]
    simp [atB]
  · rw [if_pos hd,wrap_xor]
    split <;> simp only [wrap_zero,wrap_mul,atB]

theorem poly_adjust (u : Locator) (d : B) (z : F) (hs : u.shift ≤ 33)
    (old : ∀ j < 33, 33 ≤ j+u.shift → coeff u.old j = 0) :
    poly (adjust u d) z = poly u.loc z + F.mk (divide d u.prev) * z^u.shift * poly u.old z := by
  let term := fun j => (if u.shift ≤ j then F.mk (divide d u.prev) * coeff u.old (j-u.shift) else 0) * z^j
  have t : poly (adjust u d) z = poly u.loc z + ∑ j ∈ range 33, term j := by
    unfold poly eval
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [adjusted u d j (mem_range.mp hj), add_mul]
  rw [t]
  apply congrArg (poly u.loc z + ·)
  have small : poly u.old z = eval (coeff u.old) (33-u.shift) z := by
    symm; apply sum_subset (range_mono (by omega : 33-u.shift ≤ 33))
    intro i hi hn
    rw [old i (mem_range.mp hi) (by have := mt mem_range.mpr hn; omega)]
    simp
  rw [small]
  conv_lhs => rw [show 33=u.shift+(33-u.shift) by omega, sum_range_add]
  rw [sum_eq_zero (s:=range u.shift) (f:=term) (by
    intro i hi; simp [term, Nat.not_le.mpr (mem_range.mp hi)]),zero_add]
  unfold eval
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  unfold term
  rw [if_pos (by omega), Nat.add_sub_cancel_left,pow_add]; ring

theorem moment_adjust (s : Finset Nat) (hs : Bound s) (u : Locator) (d : B)
    (hu : u.shift ≤ 33) (old : ∀ j < 33, 33 ≤ j+u.shift → coeff u.old j = 0)
    (n : Nat) (hn : u.shift ≤ n) :
    moment s n (adjust u d) = moment s n u.loc +
      F.mk (divide d u.prev) * moment s (n-u.shift) u.old := by
  unfold moment
  rw [Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [poly_adjust u d _ hu old,mul_add]
  congr 1
  have pow : X i^(n+1) * Y i^u.shift = X i^(n-u.shift+1) := by
    conv_lhs => rw [show n+1=n-u.shift+1+u.shift by omega,pow_add,
      mul_assoc,← mul_pow,XY i (hs i hi),one_pow,_root_.mul_one]
  conv_rhs => rw [← pow]
  ring

def Input (s : Finset Nat) (v : Array B) :=
  ∀ n < 32, coeff v n = ∑ i ∈ s, X i ^ (n+1)

theorem discrepancy_sum (v : Array B) (n : Nat) (u : Locator) (hn : n < 32)
    (hd : u.degree ≤ n) (one : coeff u.loc 0 = 1) :
    F.mk (discrepancy false v n u) =
      ∑ j ∈ range (u.degree+1), coeff u.loc j * coeff v (n-j) := by
  let loop := fun (d : B) (j : Nat) =>
    if j+1 ≤ u.degree then d ^^^ mul (atB u.loc (j+1)) (prevAt false v n (j+1)) else d
  have aux (k : Nat) : F.mk ((List.range k).foldl loop (atB v n)) =
      ∑ j ∈ range (min k u.degree + 1), coeff u.loc j * coeff v (n-j) := by
    induction k with
    | zero => simp only [List.range_zero,List.foldl_nil,Nat.zero_min,zero_add,sum_range_one,one,one_mul,Nat.sub_zero]; rfl
    | succ k ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      unfold loop at *
      by_cases h : k+1 ≤ u.degree
      · rw [if_pos h,wrap_xor,wrap_mul,prevAt,if_pos (by omega),ih,
          min_eq_left (by omega : k ≤ u.degree),min_eq_left h,sum_range_succ _ (k+1)]
        rfl
      · rw [if_neg h,ih,min_eq_right (by omega : u.degree ≤ k),min_eq_right (by omega : u.degree ≤ k+1)]
  have h := aux 32
  rw [min_eq_right (by omega : u.degree ≤ 32)] at h
  exact h

theorem discrepancy_moment (s : Finset Nat) (hs : Bound s) (v : Array B) (input : Input s v)
    (n : Nat) (u : Locator) (hn : n < 32) (hd : u.degree ≤ n)
    (supp : supported u.loc u.degree) (one : coeff u.loc 0 = 1) :
    F.mk (discrepancy false v n u) = moment s n u.loc := by
  rw [discrepancy_sum v n u hn hd one]
  unfold moment
  simp only [trunc u.loc u.degree (by omega) supp,eval,Finset.mul_sum]
  rw [sum_comm (s:=s)]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [input (n-j) (by omega),Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have pow : X i^(n+1) * Y i^j = X i^(n-j+1) := by
    conv_lhs => rw [show n+1=n-j+1+j by omega,pow_add,mul_assoc,← mul_pow,
      XY i (hs i hi),one_pow,_root_.mul_one]
  rw [← pow]
  ring

end VCB.BCH.Radius

#print axioms VCB.BCH.Radius.poly_adjust
#print axioms VCB.BCH.Radius.moment_adjust
#print axioms VCB.BCH.Radius.discrepancy_moment
