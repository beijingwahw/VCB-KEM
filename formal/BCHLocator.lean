import BCHUpdate

/-! Berlekamp–Massey invariant for the executable locator. The saved row
is indexed in the current time frame, including the initial sentinel row. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace VCB.BCH.Radius
open Finset

structure Inv (s : Finset Nat) (n : Nat) (u : Locator) : Prop where
  safe : Safe n u
  cap : u.degree ≤ s.card
  low : coeff u.loc 0 = 1
  bound : supported u.loc u.degree
  lag : u.shift ≤ n+1-u.degree
  spare : ∀ j < 33, n+1-u.degree < j+u.shift → coeff u.old j = 0
  vanish : ∀ k, u.degree ≤ k → k < n → moment s k u.loc = 0
  history : ∀ k, n+1-u.degree ≤ k → k < n → moment s (k-u.shift) u.old = 0
  pivot : u.shift ≤ n → moment s (n-u.shift) u.old = F.mk u.prev

theorem init_inv (s : Finset Nat) : Inv s 0 initial := by
  have h : ∀ j : Fin 32, atB initial.loc (j.val+1) = 0 := by decide +kernel
  have z (j) (hj : j<33) (hp : 0<j) : coeff initial.loc j = 0 := by
    have e := h ⟨j-1,by omega⟩
    dsimp only at e
    rw [show j-1+1=j by omega] at e
    rw [coeff,e,wrap_zero]
  refine ⟨locator_safe false #[] 0, Nat.zero_le _, ?_, z, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · decide
  · intro j hj he
    change 1 < j+1 at he
    exact z j hj (by omega)
  · intro k _ hk; omega
  · intro k _ hk; omega
  · intro h; exact absurd h (by decide)

def nextDegree (n l : Nat) (d : B) :=
  if d ≠ 0 ∧ 2*l ≤ n then n+1-l else l

theorem next_cap (s : Finset Nat) (hs : Bound s) (n : Nat) (u : Locator)
    (I : Inv s n u) (d : B) (hd : F.mk d = moment s n u.loc) :
    nextDegree n u.degree d ≤ s.card := by
  unfold nextDegree
  split
  · rename_i h
    by_contra! bad
    have z := moment_zeros s hs u.loc u.degree n (by omega) I.vanish
    apply h.1
    have e : F.mk d = 0 := hd.trans (sum_eq_zero fun i hi => by rw [z _ hi,mul_zero])
    exact congrArg F.val e
  · exact I.cap

theorem next_vanish (s : Finset Nat) (n : Nat) (hn : n < 32) (hs : Bound s)
    (u : Locator) (I : Inv s n u) (d : B) (hd : F.mk d = moment s n u.loc)
    (k : Nat) (hl : nextDegree n u.degree d ≤ k) (hk : k < n+1) :
    moment s k (adjust u d) = 0 := by
  have le := I.safe.1
  have lag := I.lag
  have old : ∀ j < 33, 33 ≤ j+u.shift → coeff u.old j = 0 :=
    fun j hj t => I.spare _ hj (by omega)
  unfold nextDegree at hl
  by_cases hz : d = 0
  · subst d
    rw [if_neg (by simp)] at hl
    have eq : moment s k (adjust u 0) = moment s k u.loc := by
      unfold moment
      refine sum_congr rfl fun i _ => ?_
      rw [poly_adjust u 0 _ (by omega) old,show divide 0 u.prev = 0 from BCH.zero_mul _,
        wrap_zero]
      simp
    rw [eq]
    by_cases e : k=n
    · subst k; exact hd.symm
    · exact I.vanish _ hl (by omega)
  have low : u.degree ≤ k ∧ n+1-u.degree ≤ k := by
    split at hl
    · omega
    · rename_i h; have e : ¬ 2*u.degree ≤ n := fun a => h ⟨hz,a⟩; omega
  rw [moment_adjust s hs u d (by omega) old _ (by omega)]
  by_cases he : k=n
  · subst k
    rw [← hd,I.pivot (by omega), divide_ok d u.prev I.safe.2.2.2.1,twice]
  · rw [I.vanish k low.1 (by omega),I.history k low.2 (by omega),mul_zero,add_zero]

theorem preserve (s : Finset Nat) (hs : Bound s) (v : Array B) (hv : Input s v)
    (n : Nat) (hn : n < 32) (u : Locator) (I : Inv s n u) :
    Inv s (n+1) (step false v n u) := by
  let d := discrepancy false v n u
  have hd : F.mk d = moment s n u.loc :=
    discrepancy_moment s hs v hv n u hn I.safe.1 I.bound I.low
  have hnxt := next_cap s hs n u I d hd
  have hv' := next_vanish s n hn hs u I d hd
  have safe := step_safe false v n u I.safe
  have hpos := I.safe.2.1
  have hle := I.safe.1
  have lag := I.lag
  have newlow : coeff (adjust u d) 0 = 1 := by
    rw [adjusted _ _ _ (by decide),if_neg (by omega),add_zero,I.low]
  have newbound : supported (adjust u d) (nextDegree n u.degree d) := by
    intro j hj h
    unfold nextDegree at h
    have big : u.degree < j := by split at h <;> omega
    rw [adjusted _ _ _ hj,I.bound j hj big,zero_add]
    split
    · by_cases e : d=0
      · rw [e,show divide 0 u.prev = 0 from BCH.zero_mul _,wrap_zero]; simp
      · rw [I.spare _ (by omega) (by
          split at h
          · omega
          · rename_i t; have a : ¬ 2*u.degree ≤ n := fun b => t ⟨e,b⟩; omega),mul_zero]
    · rfl
  have st : step false v n u =
      if d ≠ 0 ∧ 2*u.degree ≤ n then ⟨adjust u d,u.loc,n+1-u.degree,1,d⟩
      else ⟨adjust u d,u.old,u.degree,u.shift+1,u.prev⟩ := by
    simp only [step,adjust,d,Bool.false_eq_true,if_false]
  rw [st] at safe ⊢
  unfold nextDegree at hnxt newbound hv'
  split
  · rename_i h
    rw [if_pos h] at hnxt newbound hv' safe
    refine ⟨safe,hnxt,newlow,newbound,?_,?_,hv',?_,?_⟩
    · dsimp only; omega
    · intro j hj e; dsimp only at e; exact I.bound j hj (by omega)
    · intro k a b
      dsimp only at a ⊢
      exact I.vanish _ (by omega) (by omega)
    · intro _; exact hd.symm
  · rename_i h
    rw [if_neg h] at hnxt newbound hv' safe
    refine ⟨safe,hnxt,newlow,newbound,?_,?_,hv',?_,?_⟩
    · dsimp only; omega
    · intro j hj e; dsimp only at e; exact I.spare _ hj (by omega)
    · intro k a b
      dsimp only at a ⊢
      rw [show k-(u.shift+1)=k-1-u.shift by omega]
      exact I.history _ (by omega) (by omega)
    · intro h
      dsimp only at h ⊢
      rw [show n+1-(u.shift+1)=n-u.shift by omega]
      exact I.pivot (by omega)

theorem locator_inv (s : Finset Nat) (hs : Bound s) (v : Array B) (hv : Input s v)
    (n : Nat) (hn : n ≤ 32) : Inv s n (locator false v n) := by
  induction n with
  | zero => exact init_inv s
  | succ n ih => rw [locator]; exact preserve s hs v hv n (by omega) _ (ih (by omega))

theorem exact_roots (s : Finset Nat) (hs : Bound s) (ht : s.card ≤ 16)
    (v : Array B) (hv : Input s v) :
    let u := locator false v 32
    u.degree = s.card ∧ ∀ i < 255, poly u.loc (Y i) = 0 ↔ i ∈ s := by
  generalize hu : locator false v 32 = u
  have I := locator_inv s hs v hv 32 (by decide)
  rw [hu] at I
  have hn := I.cap
  have z := moment_zeros s hs u.loc u.degree 32 (by omega) I.vanish
  have card := root_card s hs u.loc _ I.safe.1 I.bound I.low z
  refine ⟨by omega, fun i hi => ⟨fun h => ?_, fun h => z i h⟩⟩
  by_contra hnot
  have hb : Bound (insert i s) := by
    intro j hj
    rcases mem_insert.mp hj with rfl|e
    · exact hi
    · exact hs j e
  have bound := root_card _ hb u.loc _ I.safe.1 I.bound I.low (by
    intro j hj
    rcases mem_insert.mp hj with rfl|e
    · exact h
    · exact z j e)
  rw [card_insert_of_notMem hnot] at bound
  omega

end VCB.BCH.Radius

#print axioms VCB.BCH.Radius.next_cap
#print axioms VCB.BCH.Radius.preserve
#print axioms VCB.BCH.Radius.locator_inv
#print axioms VCB.BCH.Radius.exact_roots
