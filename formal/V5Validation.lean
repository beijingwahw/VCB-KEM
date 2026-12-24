import V5ByteAPI

/-! The native packed-key check has a sticky 32-bit error word and
reads every triple, also after a noncanonical coefficient. Missing loads
are distinct from rejection. Addresses are byte offsets within one object. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

namespace Binary

abbrev Load := ℕ → Option UInt8
abbrev Flag := BitVec 32

def atBytes (xs : Bytes) : Load :=
  let a := xs.toArray
  fun i => a[i]?

theorem at_list (xs : Bytes) (i : ℕ) : atBytes xs i = xs[i]? := by
  simp [atBytes]

def widen (a : UInt8) : Flag := a.toBitVec.setWidth 32

def words12 (a b c : UInt8) : Flag × Flag :=
  (widen a ||| ((widen b &&& 15#32) <<< 8),
   (widen b >>> 4) ||| (widen c <<< 4))

theorem widen_nat (a : UInt8) : (widen a).toNat = a.toNat := by
  rw [widen,BitVec.toNat_setWidth,UInt8.toNat_toBitVec,Nat.mod_eq_of_lt]
  have := a.toNat_lt
  omega

theorem words_exact (a b c : UInt8) :
    (words12 a b c).1.toNat = low12 a b ∧
    (words12 a b c).2.toNat = high12 b c := by
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have e : b.toNat &&& 15 = b.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
  have l : (b.toNat &&& 15) <<< 8 < 2^32 := by rw [e,Nat.shiftLeft_eq]; omega
  have r : c.toNat <<< 4 < 2^32 := by rw [Nat.shiftLeft_eq]; omega
  simp only [words12,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_and,
    BitVec.toNat_ushiftRight,widen_nat,show (15#32).toNat = 15 by rfl,
    Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r,low12,high12,and_self]

theorem both_fit (a b c : UInt8) :
    (words12 a b c).1.toNat < 4096 ∧ (words12 a b c).2.toNat < 4096 := by
  rw [(words_exact ..).1,(words_exact ..).2,(split12 a b c).1,(split12 a b c).2]
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  omega

def fetch12 (m : Load) (off : ℕ) : Option (Flag × Flag) := do
  let a ← m off
  let b ← m (off+1)
  let c ← m (off+2)
  return words12 a b c

def flag12 (x : Flag) : Flag := if x.toNat ≥ 3329 then 1 else 0

def mark12 (bad : Flag) (v : Flag × Flag) : Flag :=
  bad ||| (flag12 v.1 ||| flag12 v.2)

theorem mark_zero (bad : Flag) (v : Flag × Flag) :
    mark12 bad v = 0#32 ↔ bad = 0#32 ∧ v.1.toNat < 3329 ∧ v.2.toNat < 3329 := by
  rw [mark12,BitVec.or_eq_zero_iff,BitVec.or_eq_zero_iff]
  have z (w : Flag) : flag12 w = 0#32 ↔ w.toNat < 3329 := by
    unfold flag12
    split <;> simp_all
  rw [z,z]

def validate (mem : Load) : ℕ → ℕ → Flag → Option Flag
  | _,0,bad => some bad
  | off,n+1,bad => do
    let v ← fetch12 mem off
    validate mem (off+3) n (mark12 bad v)

/-- A failed read propagates even with a nonzero error word. -/
theorem loads_iff (mem : Load) (off n : ℕ) (bad : Flag) :
    (validate mem off n bad).isSome = true ↔
      ∀ j < 3*n, (mem (off+j)).isSome = true := by
  induction n generalizing off bad with
  | zero => simp [validate]
  | succ n ih =>
    rw [validate]
    constructor
    · intro h
      obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp hz
      unfold fetch12 at hv
      obtain ⟨a,ha,t⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨b,hb,t⟩ := Option.bind_eq_some_iff.mp t
      obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp t
      intro j hj
      match j with
      | 0 => simp [ha]
      | 1 => simp [hb]
      | 2 => simp [hc]
      | k+3 =>
        rw [show off+(k+3) = off+3+k by omega]
        exact (ih _ _).mp (Option.isSome_iff_exists.mpr ⟨z,he⟩) k (by omega)
    · intro h
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (h 0 (by omega))
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (h 1 (by omega))
      obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (h 2 (by omega))
      rw [Nat.add_zero] at ha
      simp only [fetch12,ha,hb,hc,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
      apply (ih _ _).mpr
      intro j hj
      rw [show off+3+j = off+(3+j) by omega]
      exact h _ (by omega)

theorem sticky (mem : Load) (off n : ℕ) (bad : Flag)
    (h : validate mem off n bad = some 0#32) : bad = 0#32 := by
  induction n generalizing off bad with
  | zero => exact Option.some.inj h
  | succ n ih =>
    rw [validate] at h
    obtain ⟨v,_,he⟩ := Option.bind_eq_some_iff.mp h
    exact ((mark_zero _ _).mp (ih _ _ he)).1

theorem run_add (m : Load) (off n k : ℕ) (bad : Flag) :
    validate m off (n+k) bad =
      (validate m off n bad).bind (validate m (off+3*n) k) := by
  induction n generalizing off bad with
  | zero => simp [validate]
  | succ n ih =>
    rw [Nat.succ_add,validate,validate]
    cases e : fetch12 m off with
    | none => rfl
    | some v =>
      simp only [Option.bind_eq_bind,Option.bind_some,ih,
        show off+3+3*n = off+3*(n+1) by omega]

theorem fetch_move (m t : Load) (i j : ℕ) (eq : ∀ k, m (i+k) = t (j+k)) :
    fetch12 m i = fetch12 t j := by
  have e := eq 0
  rw [Nat.add_zero,Nat.add_zero] at e
  rw [fetch12,fetch12,e,eq 1,eq 2]

theorem run_move (m t : Load) (i j n : ℕ) (bad : Flag) (eq : ∀ k, m (i+k) = t (j+k)) :
    validate m i n bad = validate t j n bad := by
  induction n generalizing i j bad with
  | zero => rfl
  | succ n ih =>
    rw [validate,validate,fetch_move _ _ _ _ eq]
    cases h : fetch12 t j with
    | none => rfl
    | some v =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      apply ih
      intro k
      rw [Nat.add_assoc,Nat.add_assoc,eq]

theorem mem_drop (xs : Bytes) (i k : ℕ) :
    atBytes xs (i+k) = atBytes (xs.drop i) (0+k) := by
  rw [at_list,at_list,Nat.zero_add,List.getElem?_drop]

theorem valid_add (xs : Bytes) (n k : ℕ) :
    validate (atBytes xs) 0 (n+k) 0 = some 0 ↔
      validate (atBytes xs) 0 n 0 = some 0 ∧
      validate (atBytes (xs.drop (3*n))) 0 k 0 = some 0 := by
  rw [run_add,Nat.zero_add,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b,head,tail⟩
    have z := sticky _ _ _ _ tail
    subst b
    rw [run_move _ _ _ _ _ _ (mem_drop xs (3*n))] at tail
    exact ⟨head,tail⟩
  · rintro ⟨head,tail⟩
    exact ⟨0,head,(run_move _ _ _ _ _ _ (mem_drop xs (3*n))).trans tail⟩

variable {A B : Type} {n k : ℕ}

def Shape (c : Codec A) (n : ℕ) : Prop :=
  c.width = 3*n ∧ ∀ xs, validate (atBytes xs) 0 n 0 = some 0 ↔ (c.get xs).isSome

theorem pair_shape : Shape pair 1 := by
  refine ⟨rfl,?_⟩
  intro xs
  match xs with
  | [] | [_] | [_,_] =>
    simp [validate,fetch12,at_list,pair,getPair]
  | a::b::c::tail =>
    simp only [validate,fetch12,at_list,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Option.some.injEq,pair,getPair]
    rw [show (0 : Flag) = 0#32 by rfl,mark_zero,(words_exact ..).1,(words_exact ..).2]
    split <;> simp_all

theorem drop_read (c : Codec A) {xs ys : Bytes} {a : A} (h : c.get xs = some (a,ys)) :
    xs.drop c.width = ys := by
  rw [c.exactBytes xs a ys h,← c.size a,List.drop_left]

theorem prod_shape (c : Codec A) (d : Codec B) (hc : Shape c n) (hd : Shape d k) :
    Shape (prod c d) (n+k) := by
  refine ⟨by simp only [prod,hc.1,hd.1,Nat.mul_add],?_⟩
  intro xs
  rw [valid_add,hc.2,hd.2,← hc.1]
  cases e : c.get xs with
  | none => simp [prod,e]
  | some v =>
    rcases v with ⟨a,ys⟩
    rw [drop_read c e]
    cases t : d.get ys <;> simp [prod,e,t]

theorem via_shape (c : Codec A) (f : A ≃ B) (hc : Shape c n) : Shape (via c f) n := by
  refine ⟨hc.1,?_⟩
  intro xs
  rw [hc.2]
  simp only [via,Option.isSome_map]

theorem series_shape (c : Codec A) (hc : Shape c n) (r : ℕ) :
    Shape (series c r) (n*r) := by
  induction r with
  | zero =>
    refine ⟨by simp [series],?_⟩
    intro xs
    simp [series,validate]
  | succ r ih =>
    rw [series,Nat.mul_succ,Nat.add_comm (n*r) n]
    exact via_shape _ _ (prod_shape _ _ hc ih)

theorem buffered_shape (c : Codec A) (hc : Shape c n) (r : ℕ) :
    Shape (buffered c r) (n*r) := by
  have e := series_shape c hc r
  refine ⟨e.1,?_⟩
  intro xs
  rw [e.2]
  simp only [buffered,batch_eq]

theorem native_shape : Shape columns 43008 :=
  buffered_shape _ (buffered_shape _ (via_shape _ joinPairs (buffered_shape _ pair_shape 128)) 4) 84

theorem valid_columns (xs : Bytes) :
    validate (atBytes xs) 0 43008 0 = some 0 ↔ (columns.get xs).isSome :=
  native_shape.2 xs

theorem read_extent (xs : Bytes) (off n : ℕ) (nz : 0 < n) (bad : Flag) :
    (validate (atBytes xs) off n bad).isSome = true ↔ off + 3*n ≤ xs.length := by
  rw [loads_iff]
  constructor
  · intro h
    have last := h (3*n-1) (by omega)
    rw [at_list] at last
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp last
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp ha
    omega
  · intro h j hj
    rw [at_list,List.getElem?_eq_getElem (by omega)]
    rfl

theorem checked_extent (xs : Bytes) :
    (validate (atBytes xs) 0 43008 0).isSome = true ↔ 129024 ≤ xs.length :=
  read_extent _ _ _ (by decide) _

theorem index_bounds (layer row pairIndex : ℕ) (hl : layer < 84) (hr : row < 4)
    (hp : pairIndex < 128) :
    let i := (layer * 4 + row) * 128 + pairIndex
    i + 1 ≤ 43008 ∧ 3*i + 2 < 129024 ∧ (BitVec.ofNat 32 (i+1)).toNat = i+1 ∧
      (BitVec.ofNat 32 (3*i+2)).toNat = 3*i+2 := by
  simp only [BitVec.toNat_ofNat]
  omega

end Binary
end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.Binary.at_list
#print axioms VCB.QGame.Joint.V5.Loop.Binary.widen_nat
#print axioms VCB.QGame.Joint.V5.Loop.Binary.words_exact
#print axioms VCB.QGame.Joint.V5.Loop.Binary.both_fit
#print axioms VCB.QGame.Joint.V5.Loop.Binary.mark_zero
#print axioms VCB.QGame.Joint.V5.Loop.Binary.loads_iff
#print axioms VCB.QGame.Joint.V5.Loop.Binary.sticky
#print axioms VCB.QGame.Joint.V5.Loop.Binary.run_add
#print axioms VCB.QGame.Joint.V5.Loop.Binary.fetch_move
#print axioms VCB.QGame.Joint.V5.Loop.Binary.run_move
#print axioms VCB.QGame.Joint.V5.Loop.Binary.mem_drop
#print axioms VCB.QGame.Joint.V5.Loop.Binary.valid_add
#print axioms VCB.QGame.Joint.V5.Loop.Binary.pair_shape
#print axioms VCB.QGame.Joint.V5.Loop.Binary.drop_read
#print axioms VCB.QGame.Joint.V5.Loop.Binary.prod_shape
#print axioms VCB.QGame.Joint.V5.Loop.Binary.via_shape
#print axioms VCB.QGame.Joint.V5.Loop.Binary.series_shape
#print axioms VCB.QGame.Joint.V5.Loop.Binary.buffered_shape
#print axioms VCB.QGame.Joint.V5.Loop.Binary.native_shape
#print axioms VCB.QGame.Joint.V5.Loop.Binary.valid_columns
#print axioms VCB.QGame.Joint.V5.Loop.Binary.read_extent
#print axioms VCB.QGame.Joint.V5.Loop.Binary.checked_extent
#print axioms VCB.QGame.Joint.V5.Loop.Binary.index_bounds
