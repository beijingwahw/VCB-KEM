import BCHGenerator

/-! The 131-bit systematic encoder has zero syndromes, including shortening. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace VCB.BCH.Radius
open Finset

def readBit (w : Array Bool) (i : Nat) := w[i]?.getD false
def D (w : Array Bool) (k : Nat) :=
  ∑ i ∈ range 255, if readBit w i then X ((254-i)*k) else 0

theorem weighted_sum (xs : List Bool) (k : Nat) :
    F.mk (horner k 0 xs) = ∑ i ∈ range xs.length,
      if xs[i]?.getD false then X ((xs.length-1-i)*k) else 0 := by
  rw [syndrome_eq]
  induction xs with
  | nil => simp [weighted]; rfl
  | cons b xs ih =>
    rw [weighted,wrap_xor,lookup,ih,List.length_cons,sum_range_succ']
    cases b <;> simp [X, Nat.sub_right_comm, Nat.sub_sub] <;> first | rfl | ring

theorem syndrome_sum (w : Array Bool) (hw : w.size = 255) (n : Nat) (hn : n<32) :
    coeff (syndromes false w) n = D w (n+1) := by
  simp only [coeff,atB,syndromes,Array.getElem?_ofFn,dif_pos hn,Option.getD_some,
    Bool.false_eq_true,if_false,weighted_sum,Array.length_toList,Array.getElem?_toList,hw]
  rfl

theorem gen_sum (k : Fin 32) :
    (∑ j ∈ range 125, if generator j then X ((124-j)*(k.val+1)) else 0) = 0 := by
  have h := weighted_sum ((List.range 125).map generator) (k.val+1)
  rw [generator_zeros k,wrap_zero,List.length_map,List.length_range] at h
  apply Eq.trans _ h.symm
  refine sum_congr rfl fun i hi => ?_
  have e : i < (List.range 125).length := by simpa using hi
  simp [List.getElem?_map,List.getElem?_eq_getElem e]

theorem X_add (a b : Nat) : X (a+b) = X a * X b := congrArg F.mk (alpha_mul a b).symm

theorem xor_term (a b : Bool) (x : F) :
    (if a ^^ b then x else 0) = (if a then x else 0) + (if b then x else 0) := by
  cases a <;> cases b <;> simp [twice]

theorem step_sum (w : Array Bool) (hw : w.size=255) (p : Fin 131) (k : Fin 32) :
    D (encodeStep w p) (k.val+1) = D w (k.val+1) := by
  let f (i : Nat) := if decide (p.val ≤ i ∧ i < p.val+125) &&
    readBit w p.val && generator (i-p.val) then X ((254-i)*(k.val+1)) else 0
  have h : ∑ i ∈ range 255, f i = 0 := by
    rw [show 255=p.val+125+(130-p.val) by omega, sum_range_add,sum_range_add]
    have left : ∑ i ∈ range p.val, f i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      simp [f, Nat.not_le.mpr (mem_range.mp hi)]
    have right : ∑ i ∈ range (130-p.val), f (p.val+125+i) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      simp [f]
    rw [left,right,zero_add,add_zero]
    calc
      _ = (if readBit w p.val then X ((130-p.val)*(k.val+1)) else 0) *
          ∑ j ∈ range 125, if generator j then X ((124-j)*(k.val+1)) else 0 := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        have e : 254-(p.val+i)=130-p.val+(124-i) := by omega
        cases hb : readBit w p.val <;> cases hg : generator i <;>
          simp [f,hi',hb,hg,e,Nat.add_mul,X_add]
      _ = 0 := by rw [gen_sum,mul_zero]
  conv_rhs => rw [← add_zero (D w _),← h]
  unfold D
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have e := encoder_row w hw p ⟨i,mem_range.mp hi⟩ 125 (by decide)
  dsimp only at e
  rw [readBit,encodeStep,e,xor_term]
  rfl

theorem rows (w : Array Bool) (hw : w.size = 255) (n : Nat) (hn : n ≤ 131) (k : Fin 32) :
    let v := (List.range n).foldl encodeStep w
    D v (k.val+1) = D w (k.val+1) ∧ ∀ i < n, readBit v i = false := by
  induction n with
  | zero => exact ⟨rfl, fun _ h => by omega⟩
  | succ n ih =>
    let v := (List.range n).foldl encodeStep w
    have hv : v.size=255 := (encode_prefix_size _ _).trans hw
    obtain ⟨eq,low⟩ := ih (by omega)
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨(step_sum v hv ⟨n,by omega⟩ k).trans eq,fun i hi => ?_⟩
    have e := encoder_row v hv ⟨n,by omega⟩ ⟨i,by omega⟩ 125 (by decide)
    dsimp only at e
    change readBit (encodeStep v n) i = _
    rw [readBit,encodeStep,e]
    by_cases h : i=n
    · subst i; simp [show generator 0=true by decide]
    · simp [show ¬ n ≤ i by omega]; exact low i (by omega)

theorem encoded_size (m : Array Bool) (hm : m.size=131) : (encode m).size = 255 := by
  simp [encode, Array.size_extract,encode_prefix_size,hm]

theorem parity_bit (m v : Array Bool) (hm : m.size=131) (hv : v.size=255)
    (low : ∀ i < 131, readBit v i = false) (i : Nat) (hi : i < 255) :
      readBit (m ++ v.extract 131 255) i = (readBit (m ++ Array.replicate 124 false) i ^^ readBit v i) := by
    by_cases e : i<131
    · rw [low _ e]; simp [readBit,Array.getElem?_append,hm,e]
    · simp [readBit,Array.getElem?_append,hm,e,hv,
        show i-131 < 124 by omega,show 131+(i-131)=i by omega]
      rw [Array.getElem?_eq_getElem (by omega),Option.getD_some]

theorem D_xor (a b c : Array Bool) (k : Nat)
    (same : ∀ i < 255, readBit a i = (readBit b i ^^ readBit c i)) :
    D a k = D b k + D c k := by
  unfold D
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [same _ (mem_range.mp hi),xor_term]

theorem encoded_zero (m : Array Bool) (hm : m.size=131) (n : Nat) (hn : n<32) :
    D (encode m) (n+1) = 0 := by
  let w := m ++ Array.replicate 124 false
  have hw : w.size = 255 := by simp [w,hm]
  let v := (List.range 131).foldl encodeStep w
  have hv : v.size=255 := (encode_prefix_size _ _).trans hw
  obtain ⟨eq,low⟩ := rows w hw 131 (by decide) ⟨n,hn⟩
  have ds : D v (n+1) = D w (n+1) := eq
  exact (D_xor _ w v (n+1) (parity_bit m v hm hv low)).trans
    ((congrArg (D w (n+1) + ·) ds).trans (twice _))

def errors (w code : Array Bool) : Finset Nat :=
  (range 255).filter fun i => readBit w (254-i) ≠ readBit code (254-i)

theorem error_bound (w code : Array Bool) : Bound (errors w code) :=
  fun _ h => mem_range.mp (mem_filter.mp h).1

theorem reflect_sum (w c : Array Bool) (n : Nat) :
    D w (n+1) + D c (n+1) = ∑ i ∈ errors w c, X i ^ (n+1) := by
  rw [errors,sum_filter]
  unfold D
  rw [← sum_add_distrib]
  refine sum_bij' (fun i _ => 254-i) (fun i _ => 254-i) ?_ ?_ ?_ ?_ ?_
  · intro i _; exact mem_range.mpr (by dsimp only; omega)
  · intro i _; exact mem_range.mpr (by dsimp only; omega)
  · intro i hi; have := mem_range.mp hi; dsimp only; omega
  · intro i hi; have := mem_range.mp hi; dsimp only; omega
  · intro i hi
    have := mem_range.mp hi
    rw [show 254-(254-i)=i by omega,X_pow]
    cases readBit w i <;> cases readBit c i <;> simp [twice]

theorem actual_input (w m : Array Bool) (hw : w.size=255) (hm : m.size=131) :
    Input (errors w (encode m)) (syndromes false w) := by
  intro n hn
  rw [syndrome_sum w hw n hn, ← reflect_sum, encoded_zero m hm n hn,add_zero]

end VCB.BCH.Radius

#print axioms VCB.BCH.Radius.step_sum
#print axioms VCB.BCH.Radius.encoded_zero
#print axioms VCB.BCH.Radius.actual_input
