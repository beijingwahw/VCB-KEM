import BCHRecovery

/-! Block and byte semantics for the shortened decoder. No default value for a
read of uninitialized memory. Each local array has its own object identity. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace VCB.BCH.Radius.Memory
open Finset
inductive Block where
  | received | full | flags | work | other (id : Nat)
  deriving DecidableEq
open Block

def cap : Block → Nat
  | received => 252
  | other _ => 0
  | _ => 255

abbrev Heap := Block → Nat → Option B
def load (h : Heap) (b : Block) (i : Nat) :=
  if i < cap b then h b i else none

def put (h : Heap) (b : Block) (i : Nat) (v : B) : Heap :=
  fun c j => if b=c ∧ j=i then some v else h c j

def store (h : Heap) (b : Block) (i : Nat) (v : B) : Option Heap :=
  if i < cap b then some (put h b i v) else none

def Holds (h : Heap) (b : Block) (w : Array Bool) :=
  w.size = cap b ∧ ∀ i < cap b, load h b i = some (bit (readBit w i))

def Frame (b : Block) (h h' : Heap) := ∀ c, c ≠ b → h' c = h c

theorem keep {h h' : Heap} {b c : Block} {w : Array Bool}
    (r : Holds h c w) (f : Frame b h h') (ne : c ≠ b) : Holds h' c w := by
  refine ⟨r.1,fun i hi => ?_⟩
  rw [← r.2 _ hi,load,load,f c ne]

theorem write_bit {h : Heap} {b : Block} {w : Array Bool}
    (r : Holds h b w) (i : Nat) (hi : i < cap b) (v : Bool) :
    ∃ h', store h b i (bit v) = some h' ∧ Holds h' b (w.setIfInBounds i v) ∧
      Frame b h h' ∧ ∀ j, j ≠ i → h' b j = h b j := by
  refine ⟨put h b i (bit v),if_pos hi,⟨by rw [Array.size_setIfInBounds,r.1],?_⟩,?_,?_⟩
  · intro j hj
    have aux := r.2 j hj
    rw [load,if_pos hj] at aux ⊢
    by_cases e : j=i
    · subst j
      simp [put, readBit,r.1,hi]
    · simp [put,e,Ne.symm e,aux,readBit]
  · intro c ne; funext j; simp [put,Ne.symm ne]
  · intro j ne; simp [put,ne]

/-- memcpy into a distinct destination, with an optional zero prefix.
The whole read range must be initialized before any destination byte changes. -/
def copy (h : Heap) (src dst : Block) (off : Nat) : Option Heap :=
  if src ≠ dst ∧ off + cap src = cap dst ∧
      ∀ i : Fin (cap src), (load h src i.val).isSome = true then
    some (fun b j => if b=dst ∧ j < cap dst then
      if j < off then some 0 else load h src (j-off) else h b j)
  else none

theorem copy_ok {h : Heap} {src dst : Block} {w : Array Bool}
    (r : Holds h src w) (ne : src ≠ dst) (off : Nat) (len : off + cap src = cap dst) :
    ∃ h', copy h src dst off = some h' ∧ Frame dst h h' ∧
      Holds h' dst (Array.replicate off false ++ w) := by
  have init (i : Fin (cap src)) : (load h src i.val).isSome=true := by
    rw [r.2 _ i.isLt]; rfl
  rw [copy,if_pos ⟨ne,len,init⟩]
  refine ⟨_,rfl,?_,⟨by simp [r.1,len],?_⟩⟩
  · intro b nb; funext i; simp [nb]
  · intro i hi
    rw [load,if_pos hi]
    rw [if_pos ⟨rfl,hi⟩]
    by_cases e : i<off
    · simp [e,readBit,Array.getElem?_append,bit]
    · rw [if_neg e,r.2 _ (by omega)]
      simp [readBit,Array.getElem?_append,e]

def choose (enable : Bool) (a b : B) : B :=
  (select enable ((a ^^^ b).setWidth 32) (a.setWidth 32)).setWidth 8

theorem choose_bit (enable a b : Bool) :
    choose enable (bit a) (bit b) = bit (a ^^ (enable && b)) := by
  cases enable <;> cases a <;> cases b <;> decide

def instruction (enable : Bool) (h : Heap) (i : Nat) : Option Heap := do
  let a ← load h work (254-i)
  let b ← load h flags i
  store h work (254-i) (choose enable a b)

def loop (enable : Bool) (h : Heap) : Nat → Option Heap
  | 0 => some h
  | n+1 => (loop enable h n).bind fun t => instruction enable t n

theorem loop_ok {h : Heap} {w f : Array Bool} (rw' : Holds h work w)
    (rf : Holds h flags f) (enable : Bool) (n : Nat) (hn : n ≤ 255) :
    ∃ t, loop enable h n = some t ∧ Frame work h t ∧
      Holds t work (correction f enable w n) := by
  induction n with
  | zero => exact ⟨h,rfl,fun _ _ => rfl,rw'⟩
  | succ n ih =>
    obtain ⟨t,run,fr,inv⟩ := ih (by omega)
    have a : 254-n < cap work := by change 254-n < 255; omega
    have b : n < cap flags := hn
    have rf' := keep rf fr (by decide)
    obtain ⟨u,st,inv',fr',_⟩ := write_bit inv _ a
      (readBit (correction f enable w n) (254-n) ^^ (enable && readBit f n))
    refine ⟨u,?_,fun c ne => (fr' c ne).trans (fr c ne),?_⟩
    · simp only [loop,run,Option.bind_some,Option.bind_eq_bind,instruction,
        inv.2 _ a,rf'.2 _ b,choose_bit]
      exact st
    · simp only [correction,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact inv'

/-- Flags live in a separate object. Their pure producer may be evaluated
before the two copies because neither copy modifies that object. -/
def run (h : Heap) (enable : Bool) : Option Heap := do
  let a ← copy h received full 3
  let b ← copy a full work 0
  loop enable b 255

theorem buffers {r f : Array Bool} {h : Heap} (hr : Holds h received r)
    (hf : Holds h flags f) (enable : Bool) :
    ∃ t, run h enable = some t ∧ Holds t work (correction f enable (pad r) 255) ∧
      Holds t full (pad r) ∧ ∀ b, b ≠ work → b ≠ full → t b = h b := by
  obtain ⟨a,ea,fa,ra⟩ := copy_ok hr (dst:=full) (by decide) 3 rfl
  obtain ⟨b,eb,fb,rb⟩ := copy_ok ra (dst:=work) (by decide) 0 rfl
  have bw : Holds b work (pad r) := by simpa [pad] using rb
  obtain ⟨t,et,ft,rt⟩ := loop_ok bw (keep (keep hf fa (by decide)) fb (by decide))
    enable 255 (by decide)
  refine ⟨t,?_,rt,keep (keep ra fb (by decide)) ft (by decide),fun c wc fc =>
    (ft c wc).trans ((fb c wc).trans (fa c fc))⟩
  simp [run,ea,eb,et]

def rootArray (r : Array Bool) :=
  roots true (locator true (syndromes true (pad r)) 32)

theorem restored {r m : Array Bool} {h : Heap} (hr : Holds h received r)
    (hf : Holds h flags (rootArray r)) (hm : m.size = 128) (ht : distance r (wire m) ≤ 16) :
    ∃ t, run h (nonzero (syndromes true (pad r))) = some t ∧
        Holds t work (encode (pad m)) ∧ Holds t received r ∧ Holds t flags (rootArray r) ∧
        ∀ id, t (other id) = h (other id) := by
  have hm' : (pad m).size=131 := by simp [pad,hm]
  have hw : (pad r).size=255 := by
    have e : r.size=252 := hr.1
    simp [pad,e]
  have hc := encoded_size _ hm'
  have d : (errors (pad r) (encode (pad m))).card ≤ 16 := by
    unfold wire at ht
    unfold encode at ht hc ⊢
    rw [wire_weight r m _ hm hc]; exact ht
  obtain ⟨t,run',rep,_,fr⟩ := buffers hr hf (nonzero (syndromes true (pad r)))
  refine ⟨t,run',?_,?_,?_,fun id => fr _ (by simp) (by simp)⟩
  · rw [rootArray,syndromes_eq,locator_prefix _ 32 (by decide),roots_eq,
      corrected _ _ hw hc d _ (actual_input _ _ hw hm') Array.size_ofFn] at rep
    exact rep
  · exact ⟨hr.1,fun i hi => by rw [← hr.2 _ hi,load,load,fr received (by decide) (by decide)]⟩
  · exact ⟨hf.1,fun i hi => by rw [← hf.2 _ hi,load,load,fr flags (by decide) (by decide)]⟩

def flagByte (b : B) : B :=
  let v := b.setWidth 32
  (1#32 ^^^ ((v ||| (0#32 - v)) >>> 31)).setWidth 8

theorem flag_eq : ∀ b, flagByte b = bit (b == 0) := by decide +kernel

/-- Store each Chien test in ascending location order. The work buffer
and the flag object can start entirely uninitialized. -/
def fill (h : Heap) (u : Locator) : Nat → Option Heap
  | 0 => some h
  | n+1 => (fill h u n).bind fun t =>
    store t flags n (flagByte (rootValue true u n 33))

theorem fill_ok (h : Heap) (u : Locator) (n : Nat) (hn : n ≤ 255) :
    ∃ t, fill h u n = some t ∧ Frame flags h t ∧
      ∀ i < n, load t flags i = some (bit (readBit (roots true u) i)) := by
  induction n with
  | zero => exact ⟨h,rfl,fun _ _ => rfl,fun _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨t,run',fr,inv⟩ := ih (by omega)
    have bound : n < cap flags := hn
    refine ⟨put t flags n (bit (rootValue true u n 33 == 0)),?_,?_,?_⟩
    · simp only [fill,run',flag_eq]; exact if_pos bound
    · intro b nb
      rw [← fr b nb]
      funext j; simp [put,Ne.symm nb]
    · intro i hi
      have lt : i < cap flags := by change i < 255; omega
      by_cases e : i=n
      · subst i
        rw [load,if_pos lt,put,if_pos ⟨rfl,rfl⟩,readBit,roots,Array.getElem?_ofFn,
          dif_pos (show n<255 from hn),Option.getD_some]
      · rw [← inv i (by omega),load,load,if_pos lt,if_pos lt,put,if_neg (by simp [e])]

def memoryDecode (h : Heap) (r : Array Bool) : Option Heap := do
  let v := syndromes true (pad r)
  let a ← fill h (locator true v 32) 255
  run a (nonzero v)

theorem from_received {h : Heap} {r m : Array Bool} (hr : Holds h received r)
    (hm : m.size=128) (ht : distance r (wire m) ≤ 16) :
    ∃ t, memoryDecode h r = some t ∧ Holds t work (encode (pad m)) ∧
      Holds t received r ∧ Holds t flags (rootArray r) ∧
      ∀ id, t (other id) = h (other id) := by
  obtain ⟨a,e,fr,inv⟩ := fill_ok h (locator true (syndromes true (pad r)) 32) 255 (by decide)
  have hf : Holds a flags (rootArray r) := ⟨Array.size_ofFn,inv⟩
  obtain ⟨t,run',cw,recv,fl,other'⟩ := restored (keep hr fr (by decide)) hf hm ht
  exact ⟨t,by simp [memoryDecode,e,run'],cw,recv,fl,fun id =>
    (other' id).trans (fr _ (by simp))⟩

end VCB.BCH.Radius.Memory

#print axioms VCB.BCH.Radius.Memory.write_bit
#print axioms VCB.BCH.Radius.Memory.copy_ok
#print axioms VCB.BCH.Radius.Memory.loop_ok
#print axioms VCB.BCH.Radius.Memory.buffers
#print axioms VCB.BCH.Radius.Memory.restored
#print axioms VCB.BCH.Radius.Memory.fill_ok
#print axioms VCB.BCH.Radius.Memory.from_received
