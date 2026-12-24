import BCHCode
import BCHWord

/-! From bit differences on the 252-bit wire to the decoder's exact return pair. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace VCB.BCH.Radius
open Finset

theorem corrected (w code : Array Bool) (hw : w.size=255) (hc : code.size=255)
    (ht : (errors w code).card ≤ 16) (v : Array B)
    (hv : Input (errors w code) v) (sz : v.size=32) :
    correction (roots false (locator false v 32)) (nonzero v) w 255 = code := by
  let s := errors w code
  have hs := error_bound w code
  have flags (i : Nat) (hi : i < 255) :
      (nonzero v && (roots false (locator false v 32))[i]?.getD false) = true ↔ i ∈ s := by
    rw [roots,Array.getElem?_ofFn,dif_pos hi,Option.getD_some,Bool.and_eq_true]
    have e := flags_spec s hs ht v hv i hi
    refine ⟨fun h => e.mp h.2,fun h => ⟨?_,e.mpr h⟩⟩
    by_contra! he
    have empty := card_eq_zero.mp ((detection s hs ht v hv sz).mp (by simpa using he))
    exact notMem_empty _ (empty ▸ h)
  apply Array.ext
  · rw [correction_size,hw,hc]
  intro i hi hj
  have h : i<255 := by omega
  have e := correction_prefix (roots false (locator false v 32)) (nonzero v) w hw
    255 (by decide) ⟨i,h⟩
  dsimp only at e
  have r := flags (254-i) (by omega)
  rw [show s = errors w code from rfl,errors,mem_filter,show 254-(254-i)=i by omega,
    mem_range,and_iff_right (by omega : 254-i < 255)] at r
  rw [Array.getElem?_eq_getElem hi,Option.getD_some,decide_eq_true (by omega : 254-i<255),
    Bool.true_and] at e
  rw [e]
  generalize hm : (nonzero v && (roots false (locator false v 32))[254-i]?.getD false) = b at *
  unfold readBit at r
  rw [Array.getElem?_eq_getElem hj,Option.getD_some] at r
  have aux (x y t : Bool) (a : t = true ↔ x ≠ y) : (x ^^ t) = y := by
    cases x <;> cases y <;> cases t <;> simp_all
  exact aux _ _ _ r

def pad (m : Array Bool) := Array.replicate 3 false ++ m
def payload (w : Array Bool) := w.extract 3 131

theorem payload_eq (m tail : Array Bool) (hm : m.size=128) :
    payload (pad m ++ tail) = m := by
  unfold payload pad
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_extract]
  simp only [Array.size_append,Array.size_replicate,hm]
  by_cases hi : i<128
  · rw [if_pos (by omega),Array.getElem?_append,if_pos (by simp [hm]; omega),
      Array.getElem?_append,Array.size_replicate,if_neg (by omega),Nat.add_sub_cancel_left]
  · rw [if_neg (by omega),Array.getElem?_eq_none (by omega)]

theorem pack_eq (m tail : Array Bool) (hm : m.size=128) :
    output (pad m ++ tail) true = output (pad m) true := by
  have hb (i : Fin 16) (j : Nat) (hj : j<8) :
      (pad m ++ tail)[3+8*i.val+j]? = (pad m)[3+8*i.val+j]? := by
    rw [Array.getElem?_append,if_pos (by simp [pad,hm]; omega)]
  have aux (i : Fin 16) (n : Nat) (hn : n≤8) :
      (List.range n).foldl (fun a j => a ||| (bit ((pad m ++ tail)[3+8*i.val+j]?.getD false)
          <<< (7-j))) 0 =
      (List.range n).foldl (fun a j => a ||| (bit ((pad m)[3+8*i.val+j]?.getD false)
          <<< (7-j))) 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
        ih (by omega),hb i n (by omega)]
  unfold output
  apply congrArg Array.ofFn
  funext i
  exact aux i 8 (by decide)

theorem finish_ok (s : Finset Nat) (hs : Bound s) (ht : s.card ≤ 16)
    (v : Array B) (hv : Input s v) (sz : v.size=32) (code : Array Bool)
    (valid : encode (pad (payload code)) = code)
    (res : nonzero (syndromes false code) = false) :
    finish code (nonzero v) (locator false v 32) (roots false (locator false v 32))
      (syndromes false code) = (output code true,true) := by
  have ok : accept (nonzero v) s.card s.card false false = true := by
    by_cases hz : s.card = 0
    · rw [(detection s hs ht v hv sz).mpr hz]; simp [accept]
    · simp [accept,ht,show 1≤s.card by omega]
  unfold finish
  change encode (Array.replicate 3 false ++ code.extract 3 131) = code at valid
  simp only [res,valid,bne_self_eq_false,(exact_roots s hs ht v hv).1,
    count_spec s hs ht v hv,ok]

theorem decode_valid (w c : Array Bool) (hw : w.size=255) (hc : c.size=255)
    (ht : (errors w c).card ≤ 16) (hv : Input (errors w c) (syndromes false w))
    (valid : encode (pad (payload c)) = c) (res : nonzero (syndromes false c) = false) :
    let v := syndromes false w
    let u := locator false v 32
    let b := correction (roots false u) (nonzero v) w 255
    finish b (nonzero v) u (roots false u) (syndromes false b) = (output c true,true) := by
  have sz : (syndromes false w).size=32 := Array.size_ofFn
  dsimp only
  rw [corrected w c hw hc ht _ hv sz]
  exact finish_ok _ (error_bound w c) ht _ hv sz _ valid res

def wire (m : Array Bool) := (encode (pad m)).extract 3 255
def distance (a b : Array Bool) :=
  ((range 252).filter fun i => readBit a i ≠ readBit b i).card

theorem wire_weight (r m t : Array Bool) (hm : m.size=128) (ht : (pad m ++ t).size=255) :
    (errors (pad r) (pad m ++ t)).card = distance r ((pad m ++ t).extract 3 255) := by
  have same (j : Nat) (hj : j < 252) :
      readBit r j ≠ readBit ((pad m ++ t).extract 3 255) j ↔
      readBit (pad r) (3+j) ≠ readBit (pad m ++ t) (3+j) := by
    simp only [readBit,Array.getElem?_extract,ht,if_pos (by omega : j < min 255 255 - 3)]
    have rr : (pad r)[3+j]? = r[j]? := by
      rw [pad,Array.getElem?_append,Array.size_replicate,if_neg (by omega),Nat.add_sub_cancel_left]
    rw [rr]
  have low (i : Nat) (hi : i ∈ errors (pad r) (pad m ++ t)) : i<252 := by
    obtain ⟨_,hne⟩ := mem_filter.mp hi
    by_contra! e
    apply hne
    simp only [readBit,pad,Array.getElem?_append,Array.size_append,Array.size_replicate,
      hm,if_pos (by omega : 254-i<3),if_pos (by omega : 254-i<3+128)]
  unfold distance
  refine Finset.card_bij' (fun i _ => 251-i) (fun j _ => 251-j) ?_ ?_ ?_ ?_
  · intro i hi
    have a := low i hi
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp only; omega),
      (same (251-i) (by omega)).mpr (by
        rw [show 3+(251-i)=254-i by omega]; exact (mem_filter.mp hi).2)⟩
  · intro j hj
    have a := mem_range.mp (mem_filter.mp hj).1
    apply mem_filter.mpr
    dsimp only
    rw [show 254-(251-j)=3+j by omega]
    exact ⟨mem_range.mpr (by omega),(same j a).mp (mem_filter.mp hj).2⟩
  · intro i hi; have := low i hi; dsimp only; omega
  · intro j hj; have := mem_range.mp (mem_filter.mp hj).1; dsimp only; omega

theorem residual_zero (m : Array Bool) (hm : m.size=131) :
    nonzero (syndromes false (encode m)) = false := by
  rw [all_zero,show (syndromes false (encode m)).size = 32 from Array.size_ofFn]
  intro i hi
  rw [syndrome_sum _ (encoded_size m hm) i hi,encoded_zero m hm i hi]

/-- No location, distinctness, root, nonzero-syndrome or re-encoding premise. -/
theorem recover16 (native : Bool) (m r : Array Bool) (hm : m.size = 128)
    (hr : r.size = 252) (ht : distance r (wire m) ≤ 16) :
    decode native r = (output (pad m) true,true) := by
  have h : (pad m).size = 131 := by simp [pad,hm]
  have hw : (pad r).size = 255 := by simp [pad,hr]
  have hc := encoded_size _ h
  have hdist : (errors (pad r) (encode (pad m))).card ≤ 16 := by
    unfold wire at ht
    unfold encode at ht hc ⊢
    rw [wire_weight r m _ hm hc]
    exact ht
  have hp : payload (encode (pad m)) = m := payload_eq _ _ hm
  have ho : output (encode (pad m)) true = output (pad m) true := pack_eq _ _ hm
  have eq : decode false r = (output (encode (pad m)) true,true) :=
    decode_valid _ _ hw hc hdist (actual_input _ _ hw h) (by rw [hp]) (residual_zero _ h)
  rw [ho] at eq
  cases native
  · exact eq
  · exact (decode_eq r).trans eq

def bits (m : Array B) : Array Bool :=
  Array.ofFn fun i : Fin 128 => (atB m (i.val/8)).getLsbD (7-i.val%8)

def restoreByte (b : B) (n : Nat) : B :=
  (List.range n).foldl (fun a j => a ||| (bit (b.getLsbD (7-j)) <<< (7-j))) 0

set_option maxHeartbeats 3000000 in
theorem byte_identity : ∀ b, restoreByte b 8 = b := by decide +kernel

theorem pack_as_byte (w : Array Bool) (i : Nat) (b : B)
    (val : ∀ j < 8, w[3+8*i+j]?.getD false = b.getLsbD (7-j)) (n : Nat) (hn : n≤8) :
      (List.range n).foldl (fun a j => a ||| (bit (w[3+8*i+j]?.getD false)
          <<< (7-j))) 0 = restoreByte b n := by
    unfold restoreByte
    induction n with
    | zero => simp only [List.range_zero,List.foldl_nil]
    | succ n ih =>
      simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
        ih (by omega),val n (by omega)]

theorem bit_index (m : Array B) (i j : Nat) (hi : i < 16) (hj : j<8) :
      (pad (bits m))[3+8*i+j]?.getD false = (atB m i).getLsbD (7-j) := by
    rw [pad,Array.getElem?_append,Array.size_replicate,if_neg (by omega),
      show 3+8*i+j-3=8*i+j by omega,bits,Array.getElem?_ofFn,dif_pos (by omega),Option.getD_some]
    dsimp only
    rw [show (8*i+j)/8=i by omega,show (8*i+j)%8=j by omega]

theorem pack_bits (m : Array B) (hm : m.size=16) : output (pad (bits m)) true = m := by
  apply Array.ext
  · rw [output,Array.size_ofFn,hm]
  intro i _ hi
  simp only [output,Array.getElem_ofFn,if_true,pack]
  have eq := pack_as_byte (pad (bits m)) i (atB m i)
    (fun j hj => bit_index m i j (by omega) hj) 8 (by decide)
  rw [byte_identity] at eq
  exact eq.trans (by rw [atB,Array.getElem?_eq_getElem hi,Option.getD_some])

theorem recover_bytes (native : Bool) (m : Array B) (r : Array Bool) (hm : m.size=16)
    (hr : r.size=252) (ht : distance r (wire (bits m)) ≤ 16) :
    decode native r = (m,true) := by
  rw [recover16 native (bits m) r (show (bits m).size = 128 from Array.size_ofFn) hr ht,pack_bits m hm]

end VCB.BCH.Radius

#print axioms VCB.BCH.Radius.corrected
#print axioms VCB.BCH.Radius.wire_weight
#print axioms VCB.BCH.Radius.residual_zero
#print axioms VCB.BCH.Radius.recover16
#print axioms VCB.BCH.Radius.pack_bits
#print axioms VCB.BCH.Radius.recover_bytes
