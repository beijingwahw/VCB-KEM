import BCHLocator

/-! Chien search, root count and error detection in the executable decoder. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace VCB.BCH.Radius
open Finset

theorem root_fold (f : Nat → B) (x a : B) (n : Nat) :
    F.mk ((List.range n).reverse.foldl (fun v j => mul v x ^^^ f j) a) =
      F.mk a * F.mk x ^ n + ∑ j ∈ range n, F.mk (f j) * F.mk x ^ j := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.foldl_cons,ih,wrap_xor,wrap_mul,sum_range_succ,pow_succ]
    ring

theorem root_poly (u : Locator) (hb : supported u.loc u.degree) (i : Nat) :
    F.mk (rootValue false u i 33) = poly u.loc (Y i) := by
  have ht : (List.range 33).reverse.take 33 = (List.range 33).reverse :=
    List.take_of_length_le (by simp)
  rw [rootValue,ht,root_fold,wrap_zero,point]
  have zm (x : F) : 0*x=0 := by simp
  simp only [Bool.false_eq_true,if_false,table_eq,lookup,zm,zero_add]
  unfold poly
  refine sum_congr rfl fun j hj => ?_
  by_cases h : j ≤ u.degree
  · rw [if_pos h]; rfl
  · rw [if_neg h,hb j (mem_range.mp hj) (by omega)]; rfl

def hits (u : Locator) (i : Nat) := rootValue false u i 33 == 0

theorem flags_spec (s : Finset Nat) (hs : Bound s) (ht : s.card ≤ 16)
    (v : Array B) (hv : Input s v) (i : Nat) (hi : i < 255) :
    hits (locator false v 32) i = true ↔ i ∈ s := by
  rw [hits,beq_iff_eq,← (exact_roots s hs ht v hv).2 _ hi,
    ← root_poly _ (locator_inv s hs v hv 32 (by decide)).bound]
  exact ⟨fun h => congrArg F.mk h,fun h => congrArg F.val h⟩

theorem count_fold (f : Nat → Bool) (n : Nat) :
    ((List.range n).map f).foldl (fun a b => if b then a+1 else a) 0 =
      ∑ i ∈ range n, if f i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.foldl_append,ih,
      List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,sum_range_succ]
    cases f n <;> simp

theorem count_spec (s : Finset Nat) (hs : Bound s) (ht : s.card ≤ 16)
    (v : Array B) (hv : Input s v) :
    rootCount (roots false (locator false v 32)) = s.card := by
  have e (u : Locator) : (roots false u).toList = (List.range 255).map (hits u) := by
    apply List.ext_getElem
    · simp only [roots,Array.length_toList,Array.size_ofFn,List.length_map,List.length_range]
    · intro i hi _
      simp only [roots,Array.getElem_toList,Array.getElem_ofFn,List.getElem_map,List.getElem_range,hits]
  rw [rootCount,← Array.foldl_toList,e,count_fold,Finset.sum_boole,Nat.cast_id]
  apply congrArg Finset.card
  ext i
  rw [mem_filter,mem_range]
  exact ⟨fun h => (flags_spec s hs ht v hv i h.1).mp h.2, fun h =>
    ⟨hs _ h,(flags_spec s hs ht v hv i (hs _ h)).mpr h⟩⟩

theorem all_zero (v : Array B) :
    nonzero v = false ↔ ∀ i < v.size, coeff v i = 0 := by
  rw [nonzero,Array.any_eq_false]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [coeff,atB,Array.getElem?_eq_getElem hi,Option.getD_some]
  simp only [bne_iff_ne,not_not]
  exact ⟨fun h => congrArg F.mk h,fun h => congrArg F.val h⟩

theorem detection (s : Finset Nat) (hs : Bound s) (ht : s.card ≤ 16)
    (v : Array B) (hv : Input s v) (sz : v.size=32) :
    nonzero v = false ↔ s.card = 0 := by
  rw [all_zero,sz,card_eq_zero]
  constructor
  · intro hz
    have z := moments s X (fun i hi j hj h =>
      injective_exp (hs i hi) (hs j hj) (congrArg F.val h)) X (by
        intro k hk
        simp only [← pow_succ']
        rw [← hv k (by omega),hz _ (by omega)])
    exact eq_empty_of_forall_notMem fun i hi => X_ne i (z i hi)
  · rintro rfl i hi; rw [hv _ hi,sum_empty]

end VCB.BCH.Radius

#print axioms VCB.BCH.Radius.root_poly
#print axioms VCB.BCH.Radius.flags_spec
#print axioms VCB.BCH.Radius.count_spec
#print axioms VCB.BCH.Radius.detection
