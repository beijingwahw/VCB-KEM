import Std

/-! Executable models of the VCB PKE arithmetic. Array bounds and canonical
residues are part of the types. See docs/pke-formal.md for the source boundary. -/
set_option autoImplicit false
namespace VCB

def pkeQ : Nat := 3329
def pkeN : Nat := 256
def PKECoeff := Fin pkeQ
def PKEPoly := Fin pkeN → PKECoeff

def pkeAddCoeff (a b : PKECoeff) : PKECoeff := ⟨(a.1 + b.1) % pkeQ, Nat.mod_lt _ (by decide)⟩
def pkeSubCoeff (a b : PKECoeff) : PKECoeff := ⟨(a.1 + pkeQ - b.1) % pkeQ, Nat.mod_lt _ (by decide)⟩
def pkeMulCoeff (a b : PKECoeff) : PKECoeff := ⟨(a.1 * b.1) % pkeQ, Nat.mod_lt _ (by decide)⟩

def pkeCReduceOnce (value : Nat) : Nat :=
  value - pkeQ * (if pkeQ ≤ value then 1 else 0)

def pkeCModAdd (left right : PKECoeff) : PKECoeff :=
  ⟨pkeCReduceOnce (left.1 + right.1), by
    unfold pkeCReduceOnce
    by_cases h : pkeQ ≤ left.1 + right.1 <;> simp [h] <;> omega⟩

def pkeCModSub (left right : PKECoeff) : PKECoeff :=
  ⟨pkeCReduceOnce (left.1 + pkeQ - right.1), by
    unfold pkeCReduceOnce
    by_cases h : pkeQ ≤ left.1 + pkeQ - right.1 <;> simp [h] <;> omega⟩

theorem pkeCReduceOnce_mod (value : Fin (2 * pkeQ)) :
    pkeCReduceOnce value.1 = value.1 % pkeQ := by
  unfold pkeCReduceOnce
  by_cases h : pkeQ ≤ value.1
  · have hv : value.1 - pkeQ < pkeQ := by omega
    simp [h, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hv]
  · have hv : value.1 < pkeQ := by omega
    simp [h, Nat.mod_eq_of_lt hv]

theorem pkeCModAdd_matches_python (left right : PKECoeff) :
    (pkeCModAdd left right).1 = (left.1 + right.1) % pkeQ := by
  unfold pkeCModAdd
  change pkeCReduceOnce (left.1 + right.1) = (left.1 + right.1) % pkeQ
  exact pkeCReduceOnce_mod ⟨_, by omega⟩

theorem pkeCModSub_matches_python (left right : PKECoeff) :
    (pkeCModSub left right).1 = (left.1 + pkeQ - right.1) % pkeQ := by
  unfold pkeCModSub
  change pkeCReduceOnce (left.1 + pkeQ - right.1) = (left.1 + pkeQ - right.1) % pkeQ
  exact pkeCReduceOnce_mod ⟨_, by omega⟩

theorem pkeCModAdd_sound (left right : PKECoeff) :
    pkeCModAdd left right = pkeAddCoeff left right := by
  apply Fin.ext
  change (pkeCModAdd left right).1 = (pkeAddCoeff left right).1
  rw [pkeCModAdd_matches_python]
  rfl

theorem pkeCModSub_sound (left right : PKECoeff) :
    pkeCModSub left right = pkeSubCoeff left right := by
  apply Fin.ext
  change (pkeCModSub left right).1 = (pkeSubCoeff left right).1
  rw [pkeCModSub_matches_python]
  rfl


theorem pkeAddCoeff_val (a b : PKECoeff) : (pkeAddCoeff a b).1 = (a.1 + b.1) % pkeQ := rfl
theorem pkeSubCoeff_val (a b : PKECoeff) : (pkeSubCoeff a b).1 = (a.1 + pkeQ - b.1) % pkeQ := rfl
theorem pkeMulCoeff_val (a b : PKECoeff) : (pkeMulCoeff a b).1 = (a.1 * b.1) % pkeQ := rfl

def pkeAddPoly (a b : PKEPoly) : PKEPoly := fun i => pkeAddCoeff (a i) (b i)
def pkeSubPoly (a b : PKEPoly) : PKEPoly := fun i => pkeSubCoeff (a i) (b i)

theorem pkeAddPoly_apply (a b : PKEPoly) (i : Fin pkeN) : (pkeAddPoly a b i).1 = ((a i).1 + (b i).1) % pkeQ := by rfl

def pkeCompress (value width : Nat) : Nat :=
  (((value % pkeQ) * 2^width + pkeQ / 2) / pkeQ) % 2^width

def pkeDecompress (value width : Nat) : Nat :=
  (pkeQ * value + 2^(width - 1)) / 2^width

theorem pkeCompress11_bound (value : Nat) : pkeCompress value 11 < 2^11 := by
  unfold pkeCompress
  exact Nat.mod_lt _ (by decide)

theorem pkeCompress8_bound (value : Nat) : pkeCompress value 8 < 2^8 := by
  unfold pkeCompress
  exact Nat.mod_lt _ (by decide)

theorem pkeDecompress11_bound (value : Nat) (h : value < 2^11) : pkeDecompress value 11 < pkeQ := by
  unfold pkeDecompress pkeQ
  omega

theorem pkeDecompress8_bound (value : Nat) (h : value < 2^8) : pkeDecompress value 8 < pkeQ := by
  unfold pkeDecompress pkeQ
  omega

def pkeButterfly (z a b : PKECoeff) : PKECoeff × PKECoeff :=
  (pkeAddCoeff a (pkeMulCoeff z b), pkeSubCoeff a (pkeMulCoeff z b))

def pkeInvButterfly (z a b : PKECoeff) : PKECoeff × PKECoeff :=
  (pkeAddCoeff a b, pkeMulCoeff z (pkeSubCoeff b a))

theorem pkeButterfly_left (z a b : PKECoeff) : (pkeButterfly z a b).1 = pkeAddCoeff a (pkeMulCoeff z b) := rfl
theorem pkeButterfly_right (z a b : PKECoeff) : (pkeButterfly z a b).2 = pkeSubCoeff a (pkeMulCoeff z b) := rfl

theorem pkeInvButterfly_left (z a b : PKECoeff) : (pkeInvButterfly z a b).1 = pkeAddCoeff a b := rfl
theorem pkeInvButterfly_right (z a b : PKECoeff) : (pkeInvButterfly z a b).2 = pkeMulCoeff z (pkeSubCoeff b a) := rfl

def pkeNttPair (poly : PKEPoly) (left right : Fin pkeN) (z : PKECoeff) : PKEPoly :=
  fun index =>
    if index = left then (pkeButterfly z (poly left) (poly right)).1
    else if index = right then (pkeButterfly z (poly left) (poly right)).2
    else poly index

theorem pkeNttPair_left (poly : PKEPoly) (left right : Fin pkeN) (z : PKECoeff) :
    pkeNttPair poly left right z left =
      (pkeButterfly z (poly left) (poly right)).1 := by
  simp [pkeNttPair]

theorem pkeNttPair_right (poly : PKEPoly) (left right : Fin pkeN) (z : PKECoeff)
    (h : left ≠ right) :
    pkeNttPair poly left right z right =
      (pkeButterfly z (poly left) (poly right)).2 := by
  have h' : right ≠ left := Ne.symm h
  simp [pkeNttPair, h']

def pkePack12 (x y : PKECoeff) : Fin 256 × Fin 256 × Fin 256 := by
  have h0 : x.1 % 256 < 256 := Nat.mod_lt _ (by decide)
  have hx : x.1 < 3329 := by exact x.2
  have hy : y.1 < 3329 := by exact y.2
  have hxd : x.1 / 256 < 14 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    omega
  have hyd : y.1 / 16 < 209 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    omega
  have h1 : x.1 / 256 + (y.1 % 16) * 16 < 256 := by omega
  have h2 : y.1 / 16 < 256 := by omega
  exact (⟨x.1 % 256, h0⟩, ⟨x.1 / 256 + (y.1 % 16) * 16, h1⟩, ⟨y.1 / 16, h2⟩)

def pkeUnpack12Raw (bytes : Fin 256 × Fin 256 × Fin 256) : Nat × Nat :=
  (bytes.1.1 + (bytes.2.1 % 16) * 256,
    bytes.2.1 / 16 + bytes.2.2 * 16)

theorem pkeUnpack12Raw_pack12 (x y : PKECoeff) :
    pkeUnpack12Raw (pkePack12 x y) = (x.1, y.1) := by
  apply Prod.ext
  · dsimp [pkeUnpack12Raw, pkePack12]
    have hxq : x.1 < 3329 := x.2
    have hyq : y.1 < 3329 := y.2
    have hx := Nat.mod_add_div x.1 256
    have hy := Nat.mod_add_div y.1 16
    omega
  · dsimp [pkeUnpack12Raw, pkePack12]
    have hxq : x.1 < 3329 := x.2
    have hyq : y.1 < 3329 := y.2
    have hx := Nat.mod_add_div x.1 256
    have hy := Nat.mod_add_div y.1 16
    omega

theorem pkePack12_bounds (x y : PKECoeff) :
    (pkePack12 x y).1.1 < 256 ∧ (pkePack12 x y).2.1.1 < 256 ∧ (pkePack12 x y).2.2.1 < 256 := by
  constructor
  · exact (pkePack12 x y).1.2
  constructor
  · exact (pkePack12 x y).2.1.2
  · exact (pkePack12 x y).2.2.2


/-! The two reciprocal-multiply helpers share one 32-bit division. -/
def pkeEstimate (x : Nat) : Nat := x * 1290167 / 4294967296
def pkeRemainder (x : Nat) : Nat := x - pkeEstimate x * 3329
def pkeReduce (x : Nat) : Nat := pkeCReduceOnce (pkeRemainder x)
def pkeQuotient (x : Nat) : Nat :=
  pkeEstimate x + if 3329 ≤ pkeRemainder x then 1 else 0

theorem pkeBarrett_bounds (x : Nat) (hx : x < 2^32) :
    x * 1290167 < 2^64 ∧ pkeEstimate x < 2^32 ∧
    pkeEstimate x * 3329 ≤ x ∧ pkeRemainder x < 6658 := by
  unfold pkeRemainder pkeEstimate
  omega

theorem pkeBarrett_divmod (x : Nat) (hx : x < 2^32) :
    pkeReduce x = x % 3329 ∧ pkeQuotient x = x / 3329 := by
  obtain ⟨_, _, hlow, hrem⟩ := pkeBarrett_bounds x hx
  unfold pkeReduce pkeCReduceOnce pkeQ pkeQuotient
  unfold pkeRemainder at *
  split <;> omega

theorem pkeBarrett_mul (x y : PKECoeff) :
    pkeReduce (x.val * y.val) = (pkeMulCoeff x y).val := by
  have h := Nat.mul_le_mul (show x.val ≤ 3328 from Nat.le_of_lt_succ x.isLt)
    (show y.val ≤ 3328 from Nat.le_of_lt_succ y.isLt)
  exact (pkeBarrett_divmod _ (by omega)).1

def pkeCCompress (x : PKECoeff) (w : Nat) : Nat :=
  pkeQuotient (x.val * 2^w + 1664) % 2^w

theorem pkeCompress_sound (x : PKECoeff) (w : Nat) (hw : w = 8 ∨ w = 11) :
    pkeCCompress x w = pkeCompress x.val w := by
  have hx : x.val < 3329 := x.isLt
  have hs : x.val * 2^w + 1664 < 2^32 := by rcases hw with rfl | rfl <;> omega
  unfold pkeCCompress pkeCompress
  rw [(pkeBarrett_divmod _ hs).2, Nat.mod_eq_of_lt x.isLt]
  rfl

theorem pkeDot_accumulator (xs : List Nat) (len : xs.length ≤ 256)
    (bound : ∀ v ∈ xs, v ≤ 3329 * 3328) : xs.sum < 2^32 := by
  have aux (ys : List Nat) (h : ∀ v ∈ ys, v ≤ 3329 * 3328) :
      ys.sum ≤ ys.length * (3329 * 3328) := by
    induction ys with
    | nil => exact Nat.le_refl 0
    | cons v vs ih =>
      have hv := h v (by simp)
      have ht := ih (fun z hz => h z (by simp [hz]))
      simp only [List.sum_cons, List.length_cons]
      omega
  have := aux xs bound
  omega

def pkeMaskSub (r : BitVec 32) : BitVec 32 :=
  r - (3329#32 &&& (0#32 - (if 3329#32 ≤ r then 1#32 else 0#32)))

def pkeEstimate32 (x : BitVec 32) : BitVec 32 :=
  ((x.setWidth 64 * 1290167#64) >>> 32).setWidth 32

def pkeDiv32 (x : BitVec 32) : BitVec 16 × BitVec 32 :=
  let k := pkeEstimate32 x
  let r := x - k * 3329#32
  ((pkeMaskSub r).setWidth 16, k + if 3329#32 ≤ r then 1#32 else 0#32)

theorem pkeMaskSub_sound (r : BitVec 32) :
    (pkeMaskSub r).toNat = pkeCReduceOnce r.toNat := by
  unfold pkeMaskSub pkeCReduceOnce pkeQ
  have h : 3329#32 ≤ r ↔ 3329 ≤ r.toNat := by rfl
  simp only [h]
  split
  · rw [show 3329#32 &&& (0#32 - 1#32) = 3329#32 by decide, BitVec.toNat_sub]
    change (2^32 - 3329 + r.toNat) % 2^32 = r.toNat - 3329 * 1
    omega
  · simp

theorem pkeEstimate32_sound (x : BitVec 32) : (pkeEstimate32 x).toNat = pkeEstimate x.toNat := by
  obtain ⟨hm,hk,_⟩ := pkeBarrett_bounds x.toNat x.isLt
  unfold pkeEstimate32
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show x.toNat < 2^64 by omega)]
  change (x.toNat * 1290167 % 2^64 / 2^32) % 2^32 = _
  rw [Nat.mod_eq_of_lt hm]
  exact Nat.mod_eq_of_lt hk

theorem pkeDiv32_sound (x : BitVec 32) :
    (pkeDiv32 x).1.toNat = x.toNat % 3329 ∧ (pkeDiv32 x).2.toNat = x.toNat / 3329 := by
  obtain ⟨_,hk,hl,hr⟩ := pkeBarrett_bounds x.toNat x.isLt
  obtain ⟨hmod,hdiv⟩ := pkeBarrett_divmod x.toNat x.isLt
  let r := x - pkeEstimate32 x * 3329#32
  have h : r.toNat = pkeRemainder x.toNat := by
    unfold r pkeRemainder
    rw [BitVec.toNat_sub, BitVec.toNat_mul, pkeEstimate32_sound]
    change (2^32 - (pkeEstimate x.toNat * 3329 % 2^32) + x.toNat) % 2^32 = _
    omega
  change ((pkeMaskSub r).setWidth 16).toNat = _ ∧
    (pkeEstimate32 x + if 3329#32 ≤ r then 1#32 else 0#32).toNat = _
  rw [BitVec.toNat_setWidth, pkeMaskSub_sound, h, BitVec.toNat_add, pkeEstimate32_sound]
  constructor
  · change pkeReduce x.toNat % 2^16 = _
    rw [hmod]
    omega
  · simp only [show (3329#32 ≤ r) ↔ 3329 ≤ pkeRemainder x.toNat by rw [← h]; rfl]
    unfold pkeQuotient at hdiv
    split <;> rename_i hc
    · rw [if_pos hc] at hdiv
      change (pkeEstimate x.toNat + 1) % 2^32 = _
      omega
    · rw [if_neg hc] at hdiv
      change (pkeEstimate x.toNat + 0) % 2^32 = _
      omega

theorem pkeMask_ops (a b : PKECoeff) :
    let x := BitVec.ofNat 32 a.val
    let y := BitVec.ofNat 32 b.val
    ((pkeMaskSub (x + y)).setWidth 16).toNat = (pkeAddCoeff a b).val ∧
    ((pkeMaskSub (x + 3329#32 - y)).setWidth 16).toNat = (pkeSubCoeff a b).val := by
  have ha : a.val < 3329 := a.isLt
  have hb : b.val < 3329 := b.isLt
  dsimp only
  simp only [BitVec.toNat_setWidth, pkeMaskSub_sound, BitVec.toNat_sub, BitVec.toNat_add,
    BitVec.toNat_ofNat, pkeCReduceOnce, pkeAddCoeff_val, pkeSubCoeff_val, pkeQ]
  split <;> split <;> omega

-- Begin generated arithmetic (analysis/pke_lift.py)
def c_ct_lte (left : BitVec 32) (right : BitVec 32) : BitVec 32 :=
  (if (left ≤ right) then 1#32 else 0#32)

def c_ct_mask (bit : BitVec 32) : BitVec 32 :=
  (0#32 - bit)

def c_reduce_once_q (value : BitVec 32) : BitVec 32 :=
  (value - (3329#32 &&& (c_ct_mask (c_ct_lte 3329#32 value))))

def c_reduce_q (value : BitVec 32) : BitVec 16 :=
  let quotient := ((((((value).setWidth 64) * ((1290167#32).setWidth 64)) >>> 32)).setWidth 32)
  let remainder := (value - (quotient * 3329#32))
  (((c_reduce_once_q remainder)).setWidth 16)

def c_quotient_q (value : BitVec 32) : BitVec 32 :=
  let quotient := ((((((value).setWidth 64) * ((1290167#32).setWidth 64)) >>> 32)).setWidth 32)
  let remainder := (value - (quotient * 3329#32))
  (quotient + (c_ct_lte 3329#32 remainder))

def c_modular_add (left : BitVec 16) (right : BitVec 16) : BitVec 16 :=
  (((c_reduce_once_q (((left).setWidth 32) + ((right).setWidth 32)))).setWidth 16)

def c_modular_subtract (left : BitVec 16) (right : BitVec 16) : BitVec 16 :=
  (((c_reduce_once_q ((((left).setWidth 32) + 3329#32) - ((right).setWidth 32)))).setWidth 16)

def py_add (x y : Int) : Int := (x + y) % 3329

def py_subtract (x y : Int) : Int := (x - y) % 3329
-- End generated arithmetic

theorem pkeSource_divmod (x : BitVec 32) :
    (c_reduce_q x).toNat = x.toNat % 3329 ∧
    (c_quotient_q x).toNat = x.toNat / 3329 := by
  exact pkeDiv32_sound x

theorem pkeSource_add_sub (a b : PKECoeff) :
    let x := BitVec.ofNat 16 a.val
    let y := BitVec.ofNat 16 b.val
    ((c_modular_add x y).toNat : Int) = py_add a.val b.val ∧
      ((c_modular_subtract x y).toNat : Int) = py_subtract a.val b.val := by
  have widen (v : PKECoeff) :
      (BitVec.ofNat 16 v.val).setWidth 32 = BitVec.ofNat 32 v.val := by
    have hv : v.val < 3329 := v.isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  dsimp only [c_modular_add, c_modular_subtract]
  rw [widen a, widen b]
  have h := pkeMask_ops a b
  dsimp only at h
  unfold c_reduce_once_q c_ct_mask c_ct_lte
  unfold pkeMaskSub at h
  rw [h.1, h.2]
  have ha : a.val < 3329 := a.isLt
  have hb : b.val < 3329 := b.isLt
  dsimp only [py_add, py_subtract, pkeAddCoeff, pkeSubCoeff, pkeQ]
  omega

def pkeCMul (a b : PKECoeff) : PKECoeff :=
  let v := pkeReduce (a.val * b.val)
  ⟨v, by rw [show v = _ from pkeBarrett_mul a b]; exact (pkeMulCoeff a b).isLt⟩

theorem pkeCMul_sound (a b : PKECoeff) : pkeCMul a b = pkeMulCoeff a b :=
  Fin.ext (pkeBarrett_mul a b)

theorem pkeBaseMul_sound (a b c d z : PKECoeff) :
    let even := pkeCModAdd (pkeCMul a c) (pkeCMul (pkeCMul z b) d)
    let odd := pkeReduce (a.val * d.val + b.val * c.val)
    (even.val, odd) = ((a.val * c.val + z.val * b.val * d.val) % pkeQ,
      (a.val * d.val + b.val * c.val) % pkeQ) := by
  have limit (u v : PKECoeff) : u.val * v.val ≤ 3328 * 3328 :=
    Nat.mul_le_mul (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
  have h1 := limit a d
  have h2 := limit b c
  dsimp only
  rw [(pkeBarrett_divmod _ (by omega)).1, pkeCModAdd_sound]
  simp only [pkeCMul_sound, pkeAddCoeff_val, pkeMulCoeff_val, Nat.mod_mul_mod,
    Nat.mod_add_mod, Nat.add_mod_mod]
  rfl

structure PKEOp where
  lo : Fin pkeN
  hi : Fin pkeN
  separate : lo ≠ hi
  twiddle : PKECoeff
  inverse : Bool

def pkeStore (p : PKEPoly) (i : Fin pkeN) (v : PKECoeff) : PKEPoly :=
  fun j => if j = i then v else p j

/-- C reads the old left operand again after the right store in a forward step.
An inverse step saves it before writing the sum. -/
def pkeCStep (p : PKEPoly) (op : PKEOp) : PKEPoly :=
  if op.inverse then
    let old := p op.lo
    let diff := pkeCModSub (p op.hi) old
    let p' := pkeStore p op.lo (pkeCModAdd old (p op.hi))
    pkeStore p' op.hi (pkeCMul op.twiddle diff)
  else
    let t := pkeCMul op.twiddle (p op.hi)
    let p' := pkeStore p op.hi (pkeCModSub (p op.lo) t)
    pkeStore p' op.lo (pkeCModAdd (p' op.lo) t)

def pkeSpecStep (p : PKEPoly) (op : PKEOp) : PKEPoly :=
  let pair := if op.inverse then pkeInvButterfly else pkeButterfly
  let v := pair op.twiddle (p op.lo) (p op.hi)
  fun i => if i = op.lo then v.1 else if i = op.hi then v.2 else p i

theorem pkeStep_sound (p : PKEPoly) (op : PKEOp) : pkeCStep p op = pkeSpecStep p op := by
  funext i
  by_cases hl : i = op.lo
  · subst i
    cases e : op.inverse <;> simp [e, pkeCStep, pkeStore, pkeSpecStep, op.separate,
      pkeButterfly, pkeInvButterfly, pkeCModAdd_sound, pkeCMul_sound]
  · cases e : op.inverse <;> simp [e, pkeCStep, pkeStore, pkeSpecStep, hl,
      pkeButterfly, pkeInvButterfly, pkeCModSub_sound, pkeCMul_sound]

theorem pkeStep_frame (p : PKEPoly) (op : PKEOp) (i : Fin pkeN)
    (hl : i ≠ op.lo) (hh : i ≠ op.hi) : pkeCStep p op i = p i := by
  simp [pkeStep_sound, pkeSpecStep, hl, hh]

theorem pkeEveryPrefix (ops : List PKEOp) (k : Nat) (p : PKEPoly) :
    (ops.take k).foldl pkeCStep p = (ops.take k).foldl pkeSpecStep p := by
  rw [show pkeCStep = pkeSpecStep from funext fun a => funext (pkeStep_sound a)]

def pkeReverse7 (i : Nat) : Nat :=
  ((List.range 7).foldl (fun s _ => (s.1 / 2, s.2 * 2 + s.1 % 2)) (i, 0)).2

def pkeZeta (i : Nat) : PKECoeff :=
  ⟨17 ^ pkeReverse7 i % 3329, Nat.mod_lt _ (by decide)⟩

def pkeSpan (stage : Fin 7) : Nat := 2 ^ (stage.val + 1)
def pkeLeft (len slot : Nat) : Nat := slot + slot / len * len
def pkeTableIndex (inv : Bool) (len slot : Nat) : Nat :=
  if inv then 256 / len - 1 - slot / len else 128 / len + slot / len

theorem pkeIndices (stage : Fin 7) (slot : Fin 128) (inv : Bool) :
    let len := pkeSpan stage
    let i := pkeLeft len slot.val
    let k := pkeTableIndex inv len slot.val
    i < i + len ∧ i + len < 256 ∧ 1 ≤ k ∧ k < 128 := by
  have h : ∀ s : Fin 7, pkeSpan s ∈ [2,4,8,16,32,64,128] := by decide
  have hl := h stage
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  dsimp only [pkeLeft, pkeTableIndex]
  rcases hl with h|h|h|h|h|h|h <;> rw [h] <;> split <;> omega

def pkeOpAt (inv : Bool) (stage : Fin 7) (slot : Fin 128) : PKEOp :=
  let len := pkeSpan stage
  let i := pkeLeft len slot.val
  have h := pkeIndices stage slot inv
  { lo := ⟨i, Nat.lt_trans h.1 h.2.1⟩, hi := ⟨i+len, h.2.1⟩,
    separate := fun he => (Nat.ne_of_lt h.1) (congrArg Fin.val he)
    twiddle := pkeZeta (pkeTableIndex inv len slot.val)
    inverse := inv }

def pkeSchedule (inv : Bool) : List PKEOp :=
  let stages := List.finRange 7
  (if inv then stages else stages.reverse).flatMap fun stage =>
    (List.finRange 128).map (pkeOpAt inv stage)

theorem pkeSchedule_length (inv : Bool) : (pkeSchedule inv).length = 896 := by
  have aux (ss : List (Fin 7)) :
      (ss.flatMap fun stage => (List.finRange 128).map (pkeOpAt inv stage)).length =
        ss.length * 128 := by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
        ih, List.length_cons]
      omega
  unfold pkeSchedule
  dsimp only
  rw [aux]
  cases inv <;> simp

def pkeScale (mul : PKECoeff → PKECoeff → PKECoeff) (p : PKEPoly) : PKEPoly :=
  fun i => mul ⟨3303, by decide⟩ (p i)

def pkeTransform (step : PKEPoly → PKEOp → PKEPoly)
    (mul : PKECoeff → PKECoeff → PKECoeff) (inv : Bool) (p : PKEPoly) : PKEPoly :=
  let result := (pkeSchedule inv).foldl step p
  if inv then pkeScale mul result else result

theorem pkeTransform_sound (inv : Bool) (p : PKEPoly) :
    pkeTransform pkeCStep pkeCMul inv p = pkeTransform pkeSpecStep pkeMulCoeff inv p := by
  rw [show pkeCStep = pkeSpecStep from funext fun a => funext (pkeStep_sound a),
    show pkeCMul = pkeMulCoeff from funext fun a => funext (pkeCMul_sound a)]

theorem pkeScale_inverse : 3303 * 128 % 3329 = 1 := by decide

/-! Each unsigned row is the corresponding signed negacyclic coefficient
plus a multiple of q, including when the stored residue is zero. -/
def pkeRightIndex (b : Fin 2) (i : Fin 256) : Fin 256 :=
  ⟨if i.val ≤ b.val then b.val - i.val else 256 + b.val - i.val, by split <;> omega⟩

def pkeCTerm (x y : PKEPoly) (b : Fin 2) (i : Fin 256) : Nat :=
  (if i.val ≤ b.val then (x i).val else 3329 - (x i).val) * (y (pkeRightIndex b i)).val

def pkeSignedTerm (x y : PKEPoly) (b : Fin 2) (i : Fin 256) : Int :=
  let v : Int := (x i).val * (y (pkeRightIndex b i)).val
  if i.val ≤ b.val then v else -v

theorem pkeDot_row (x y : PKEPoly) (b : Fin 2) (is : List (Fin 256)) (h : is.length ≤ 256) :
    let acc := (is.map (pkeCTerm x y b)).sum
    acc < 2^32 ∧ (pkeReduce acc : Int) = (is.map (pkeSignedTerm x y b)).sum % 3329 := by
  have bound : (is.map (pkeCTerm x y b)).sum < 2^32 := by
    apply pkeDot_accumulator _ (by simpa using h)
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    have hx : (x i).val < 3329 := (x i).isLt
    unfold pkeCTerm
    exact Nat.mul_le_mul (by split <;> omega) (Nat.le_of_lt_succ (y _).isLt)
  have eq (js : List (Fin 256)) :
      ((js.map (pkeCTerm x y b)).sum : Int) % 3329 =
        (js.map (pkeSignedTerm x y b)).sum % 3329 := by
    induction js with
    | nil => rfl
    | cons i js ih =>
      have hx : (x i).val < 3329 := (x i).isLt
      simp only [List.map_cons, List.sum_cons, Int.natCast_add, pkeCTerm, pkeSignedTerm]
      split
      · rw [Int.natCast_mul]
        omega
      · rw [Int.natCast_mul, Int.natCast_sub (Nat.le_of_lt hx), Int.sub_mul]
        omega
  dsimp only
  refine ⟨bound, ?_⟩
  rw [(pkeBarrett_divmod _ bound).1, Int.natCast_emod]
  exact eq is

theorem pkeDot_prefix (x y : PKEPoly) (b : Fin 2) (k : Nat) :
    let is := (List.finRange 256).take k
    let acc := (is.map (pkeCTerm x y b)).sum
    acc < 2^32 ∧ (pkeReduce acc : Int) = (is.map (pkeSignedTerm x y b)).sum % 3329 := by
  exact pkeDot_row x y b _ (by simp [Nat.min_le_right])

/-- For pack11 and unpack11 the largest live accumulator is 18 bits. -/
theorem pkePack11_step (bits acc v : Nat) (hb : bits < 8) (ha : acc < 2^bits)
    (hv : v < 2048) :
    let next := acc + v * 2^bits
    next < 2^18 ∧ next % 2^bits = acc ∧ next / 2^bits = v ∧
    next / 256^(if bits + 11 ≥ 16 then 2 else 1) < 2^((bits + 11) % 8) := by
  have h : bits = 0 ∨ bits = 1 ∨ bits = 2 ∨ bits = 3 ∨ bits = 4 ∨ bits = 5 ∨
      bits = 6 ∨ bits = 7 := by omega
  dsimp only
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> omega

abbrev PKEBuffer := Vector PKECoeff pkeN

def pkeWritePair (v : PKEBuffer) (op : PKEOp) : PKEBuffer :=
  let out := pkeCStep v.get op
  if op.inverse then
    (v.set op.lo.val (out op.lo) op.lo.isLt).set op.hi.val (out op.hi) op.hi.isLt
  else
    (v.set op.hi.val (out op.hi) op.hi.isLt).set op.lo.val (out op.lo) op.lo.isLt

theorem pkeWritePair_sound (v : PKEBuffer) (op : PKEOp) :
    (pkeWritePair v op).get = pkeSpecStep v.get op := by
  funext i
  have hne : op.lo.val ≠ op.hi.val := fun h => op.separate (Fin.ext h)
  rw [← pkeStep_sound]
  by_cases hl : i = op.lo
  · subst i
    cases h : op.inverse <;> simp [pkeWritePair, h, Vector.get, Ne.symm hne]
  by_cases hh : i = op.hi
  · subst i
    cases h : op.inverse <;> simp [pkeWritePair, h, Vector.get, hne]
  have hn : i.val ≠ op.lo.val := fun h => hl (Fin.ext h)
  have hm : i.val ≠ op.hi.val := fun h => hh (Fin.ext h)
  rw [pkeStep_frame _ _ _ hl hh]
  cases h : op.inverse <;> simp [pkeWritePair, h, Vector.get, Ne.symm hn, Ne.symm hm]

theorem pkeBuffer_refines (ops : List PKEOp) (v : PKEBuffer) :
    (ops.foldl pkeWritePair v).get = ops.foldl pkeSpecStep v.get := by
  induction ops generalizing v with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, pkeWritePair_sound]

/-! Replay fixed public test inputs only. Each emitted event identifies
a store or an accumulator update, in program order. -/
def readPolynomial (stream : IO.FS.Stream) : IO PKEBuffer := do
  let words := (← stream.getLine).trim.splitOn " "
  let xs ← words.toArray.mapM fun s => do
    let some n := s.toNat? | throw (IO.userError "invalid coefficient")
    if h : n < pkeQ then pure (⟨n,h⟩ : PKECoeff)
    else throw (IO.userError "noncanonical coefficient")
  if h : xs.size = pkeN then return ⟨xs,h⟩
  throw (IO.userError "expected 256 coefficients")

def traceTransform (input : PKEBuffer) (inv : Bool) : IO PKEBuffer := do
  let mut v := input
  for op in pkeSchedule inv do
    let a := v.get op.lo
    let b := v.get op.hi
    v := pkeWritePair v op
    let x := (v.get op.lo).val
    let y := (v.get op.hi).val
    if inv then
      IO.println s!"I {op.lo.val} {op.twiddle.val} {(pkeCModSub b a).val} {x}"
      IO.println s!"i {op.hi.val} {y}"
    else
      IO.println s!"F {op.hi.val} {op.twiddle.val} {(pkeCMul op.twiddle b).val} {y}"
      IO.println s!"f {op.lo.val} {x}"
  if inv then
    v := Vector.ofFn (pkeScale pkeCMul v.get)
    for i in List.finRange pkeN do
      IO.println s!"S {i.val} {(v.get i).val}"
  return v

def traceProduct (x y : PKEBuffer) : IO PKEBuffer := do
  let mut out := x
  for j in List.finRange 128 do
    let i := 2*j.val
    have hi : i+1 < pkeN := by unfold pkeN; omega
    have hi' : i < pkeN := by omega
    let z := pkeZeta (64 + j.val / 2)
    let factor := if j.val % 2 = 0 then z.val else 3329 - z.val
    let a := x[i].val
    let b := x[i+1].val
    let c := y[i].val
    let d := y[i+1].val
    let u := pkeReduce (a*c)
    let w := pkeReduce (pkeReduce (factor*b) * d)
    let even := pkeCReduceOnce (u+w)
    let odd := pkeReduce (a*d+b*c)
    if he : even < pkeQ then
      if ho : odd < pkeQ then
        out := (out.set i ⟨even, he⟩).set (i+1) ⟨odd,ho⟩
      else throw (IO.userError "odd coefficient overflow")
    else throw (IO.userError "even coefficient overflow")
    IO.println s!"M {i} {factor} {even}"
    IO.println s!"m {i+1} {odd}"
  return out

def traceCase (stream : IO.FS.Stream) : IO Unit := do
  let x ← readPolynomial stream
  let y ← readPolynomial stream
  let a ← traceTransform x false
  let b ← traceTransform y false
  let c ← traceProduct a b
  let v ← traceTransform c true
  let mut l := 0
  let mut r := 0
  for i in List.finRange 256 do
    l := l + pkeCTerm x.get y.get ⟨0,by decide⟩ i
    r := r + pkeCTerm x.get y.get ⟨1,by decide⟩ i
    if i.val > 0 then IO.println s!"D {i.val} {l} {r}"
  unless pkeReduce l == v[0].val && pkeReduce r == v[1].val do
    throw (IO.userError "prefix differs from transform")
  IO.println s!"R {pkeReduce l} {pkeReduce r}"

/-! Byte-aligned little-endian streams. A loop iteration writes one or two
bytes (pack) or consumes one or two bytes (unpack). The accumulator is
the live low-order fragment of the stream, with no padding bits. -/
def pkeFeed (bits acc v : Nat) : Nat :=
  (BitVec.ofNat 64 acc ||| (BitVec.ofNat 64 v <<< bits)).toNat

theorem pkeFeed_sound (bits acc v : Nat) (ha : acc < 2^bits)
    (h : acc + v * 2^bits < 2^64) :
    pkeFeed bits acc v = acc ||| (v <<< bits) ∧
    pkeFeed bits acc v = acc + v * 2^bits := by
  have hv : v < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right v (by exact Nat.two_pow_pos bits))
      (by omega)
  have hs : v <<< bits < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  unfold pkeFeed
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : acc < 2^64), Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hs]
  refine ⟨rfl, ?_⟩
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq, Nat.add_comm]

theorem pkeDrain_sound (a : BitVec 64) :
    (a.setWidth 8).toNat = a.toNat % 256 ∧
    (a >>> 8).toNat = a.toNat / 256 ∧
    ((a &&& 2047#64).setWidth 16).toNat = a.toNat % 2048 ∧
    (a >>> 11).toNat = a.toNat / 2048 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h : (2047#64).toNat = 2^11 - 1 := by decide
  rw [h, Nat.and_two_pow_sub_one_eq_mod]
  omega

def pkeDigits {base : Nat} : List (Fin base) → Nat
  | [] => 0
  | d :: ds => d.val + base * pkeDigits ds

theorem pkeDigits_unique (xs ys : List (Fin 2048)) (hl : xs.length = ys.length)
    (he : pkeDigits xs = pkeDigits ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons] at hl
      simp only [pkeDigits] at he
      have h : x = y := Fin.ext (by omega)
      rw [h, ih ys (by omega) (by omega)]

def pkeByte (a : Nat) : Fin 256 := ⟨a % 256, Nat.mod_lt _ (by decide)⟩

def pkePack11Stream (bits acc : Nat) : List (Fin 2048) → List (Fin 256)
  | [] => []
  | v :: vs =>
    let a := pkeFeed bits acc v.val
    if bits + 11 ≥ 16 then
      pkeByte a :: pkeByte (a / 256) :: pkePack11Stream (bits + 11 - 16) (a / 65536) vs
    else
      pkeByte a :: pkePack11Stream (bits + 11 - 8) (a / 256) vs

set_option maxHeartbeats 1400000 in
theorem pkePack11_stream (xs : List (Fin 2048)) (bits acc : Nat) (hb : bits < 8)
    (ha : acc < 2^bits) (aligned : (bits + 11 * xs.length) % 8 = 0) :
    let bs := pkePack11Stream bits acc xs
    8 * bs.length = bits + 11 * xs.length ∧
    pkeDigits bs = acc + 2^bits * pkeDigits xs := by
  induction xs generalizing bits acc with
  | nil =>
    simp at aligned
    have h : bits = 0 := by omega
    subst bits
    simp at ha
    simp [pkePack11Stream, pkeDigits, ha]
  | cons v vs ih =>
    simp only [List.length_cons] at aligned
    have h : bits = 0 ∨ bits = 1 ∨ bits = 2 ∨ bits = 3 ∨ bits = 4 ∨
        bits = 5 ∨ bits = 6 ∨ bits = 7 := by omega
    have feed := (pkeFeed_sound bits acc v.val ha (by
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all only [Nat.reducePow] <;> omega)).2
    simp only [pkePack11Stream, feed]
    split
    · have tail := ih (bits + 11 - 16) ((acc + v.val * 2^bits) / 65536)
        (by omega) (by
          rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub] <;> omega) (by omega)
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [List.length_cons, pkeDigits, pkeByte, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] at tail ⊢ <;> omega
    · have tail := ih (bits + 11 - 8) ((acc + v.val * 2^bits) / 256)
        (by omega) (by
          rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub] <;> omega) (by omega)
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [List.length_cons, pkeDigits, pkeByte, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] at tail ⊢ <;> omega

def pkeWord11 (x : Nat) : Fin 2048 := ⟨x % 2048, Nat.mod_lt _ (by decide)⟩

def pkeUnpack11Stream : Nat → Nat → Nat → List (Fin 256) → Option (List (Fin 2048))
  | 0, bits, acc, bs => if bits = 0 ∧ acc = 0 ∧ bs = [] then some [] else none
  | _+1, _, _, [] => none
  | n+1, bits, acc, b :: bs =>
    let a := pkeFeed bits acc b.val
    if bits + 8 < 11 then
      match bs with
      | [] => none
      | c :: cs =>
        let d := pkeFeed (bits + 8) a c.val
        (pkeUnpack11Stream n (bits + 16 - 11) (d / 2048) cs).map (List.cons (pkeWord11 d))
    else
      (pkeUnpack11Stream n (bits + 8 - 11) (a / 2048) bs).map (List.cons (pkeWord11 a))

set_option maxHeartbeats 1500000 in
theorem pkeUnpack11_stream (n bits acc : Nat) (bs : List (Fin 256)) (hb : bits < 8)
    (ha : acc < 2^bits) (aligned : bits + 8 * bs.length = 11 * n) :
    ∃ xs, pkeUnpack11Stream n bits acc bs = some xs ∧ xs.length = n ∧
    pkeDigits xs = acc + 2^bits * pkeDigits bs := by
  induction n generalizing bits acc bs with
  | zero =>
    have h : bits = 0 := by omega
    have he : bs = [] := List.length_eq_zero_iff.mp (by omega)
    subst bits bs
    simp at ha
    exact ⟨[], by simp [pkeUnpack11Stream, pkeDigits, ha]⟩
  | succ n ih =>
    cases bs with
    | nil => simp only [List.length_nil] at aligned; omega
    | cons b bs =>
      simp only [List.length_cons] at aligned
      have h : bits = 0 ∨ bits = 1 ∨ bits = 2 ∨ bits = 3 ∨ bits = 4 ∨
          bits = 5 ∨ bits = 6 ∨ bits = 7 := by omega
      have feed := (pkeFeed_sound bits acc b.val ha (by
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all only [Nat.reducePow] <;> omega)).2
      simp only [pkeUnpack11Stream, feed]
      split
      · cases bs with
        | nil => simp only [List.length_nil] at aligned; omega
        | cons c cs =>
          simp only [List.length_cons] at aligned
          have hs : bits = 0 ∨ bits = 1 ∨ bits = 2 := by omega
          have next := (pkeFeed_sound (bits+8) (acc + b.val * 2^bits) c.val
            (by rcases hs with rfl|rfl|rfl <;> simp_all only [Nat.reducePow, Nat.reduceAdd] <;> omega)
            (by rcases hs with rfl|rfl|rfl <;> simp_all only [Nat.reducePow, Nat.reduceAdd] <;> omega)).2
          obtain ⟨xs, he, hl, hd⟩ := ih (bits + 16 - 11)
            ((acc + b.val * 2^bits + c.val * 2^(bits+8)) / 2048) cs (by omega)
            (by rcases hs with rfl|rfl|rfl <;> simp_all only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub] <;> omega)
            (by omega)
          simp only [next, he, Option.map_some, Option.some.injEq, exists_eq_left',
            List.length_cons, hl, true_and, pkeDigits, pkeWord11]
          rcases hs with rfl|rfl|rfl <;>
            simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub] at hd ⊢ <;> omega
      · obtain ⟨xs, he, hl, hd⟩ := ih (bits + 8 - 11) ((acc + b.val * 2^bits) / 2048) bs
          (by omega)
          (by rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub] <;> omega)
          (by omega)
        simp only [he, Option.map_some, Option.some.injEq, exists_eq_left',
          List.length_cons, hl, true_and, pkeDigits, pkeWord11]
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub] at hd ⊢ <;> omega

theorem pkePack11_roundtrip (xs : List (Fin 2048)) (h : xs.length = 1024) :
    let bs := pkePack11Stream 0 0 xs
    bs.length = 1408 ∧ pkeUnpack11Stream 1024 0 0 bs = some xs := by
  obtain ⟨hl, hp⟩ := pkePack11_stream xs 0 0 (by decide) (by decide) (by omega)
  obtain ⟨ys, he, hy, hu⟩ := pkeUnpack11_stream 1024 0 0 (pkePack11Stream 0 0 xs)
    (by decide) (by decide) (by omega)
  simp at hp hu
  have same := pkeDigits_unique ys xs (by omega) (hu.trans hp)
  exact ⟨by omega, same ▸ he⟩

def traceCodec : IO Unit := do
  for w in [8, 11] do
    for i in List.finRange pkeQ do
      IO.println s!"C {w} {i.val} {pkeCCompress i w}"
    for i in [:2^w] do
      IO.println s!"U {w} {i} {pkeDecompress i w}"
  let words : List (Fin 2048) := (List.range 1024).map fun i =>
    ⟨(131 * i) % 2048, Nat.mod_lt _ (by decide)⟩
  let bytes := pkePack11Stream 0 0 words
  let some ys := pkeUnpack11Stream 1024 0 0 bytes
    | throw (IO.userError "unaligned stream")
  unless bytes.length == 1408 && ys == words do
    throw (IO.userError "codec roundtrip")
  for b in bytes, i in [:bytes.length] do
    IO.println s!"P {i} {b.val}"
  for y in ys, i in [:ys.length] do
    IO.println s!"W {i} {y.val}"

#print axioms VCB.pkeCReduceOnce_mod
#print axioms VCB.pkeCModAdd_matches_python
#print axioms VCB.pkeCModSub_matches_python
#print axioms VCB.pkeCModAdd_sound
#print axioms VCB.pkeCModSub_sound
#print axioms VCB.pkeAddCoeff_val
#print axioms VCB.pkeSubCoeff_val
#print axioms VCB.pkeMulCoeff_val
#print axioms VCB.pkeAddPoly_apply
#print axioms VCB.pkeCompress11_bound
#print axioms VCB.pkeCompress8_bound
#print axioms VCB.pkeDecompress11_bound
#print axioms VCB.pkeDecompress8_bound
#print axioms VCB.pkeButterfly_left
#print axioms VCB.pkeButterfly_right
#print axioms VCB.pkeInvButterfly_left
#print axioms VCB.pkeInvButterfly_right
#print axioms VCB.pkeNttPair_left
#print axioms VCB.pkeNttPair_right
#print axioms VCB.pkeUnpack12Raw_pack12
#print axioms VCB.pkePack12_bounds
#print axioms VCB.pkeBarrett_bounds
#print axioms VCB.pkeBarrett_divmod
#print axioms VCB.pkeBarrett_mul
#print axioms VCB.pkeCompress_sound
#print axioms VCB.pkeDot_accumulator
#print axioms VCB.pkeMaskSub_sound
#print axioms VCB.pkeEstimate32_sound
#print axioms VCB.pkeDiv32_sound
#print axioms VCB.pkeMask_ops
#print axioms VCB.pkeCMul_sound
#print axioms VCB.pkeBaseMul_sound
#print axioms VCB.pkeStep_sound
#print axioms VCB.pkeStep_frame
#print axioms VCB.pkeEveryPrefix
#print axioms VCB.pkeIndices
#print axioms VCB.pkeSchedule_length
#print axioms VCB.pkeTransform_sound
#print axioms VCB.pkeScale_inverse
#print axioms VCB.pkeDot_row
#print axioms VCB.pkeDot_prefix
#print axioms VCB.pkePack11_step
#print axioms VCB.pkeWritePair_sound
#print axioms VCB.pkeBuffer_refines
#print axioms VCB.pkeFeed_sound
#print axioms VCB.pkeDrain_sound
#print axioms VCB.pkeDigits_unique
#print axioms VCB.pkePack11_stream
#print axioms VCB.pkeUnpack11_stream
#print axioms VCB.pkePack11_roundtrip
#print axioms VCB.pkeSource_divmod
#print axioms VCB.pkeSource_add_sub
end VCB

def main : IO Unit := do
  let stream ← IO.getStdin
  let some n := (← stream.getLine).trim.toNat? | throw (IO.userError "missing case count")
  for _ in [:n] do VCB.traceCase stream
  VCB.traceCodec
