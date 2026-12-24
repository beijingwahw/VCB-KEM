import PKE
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! The scheduled incomplete NTT is an algebra isomorphism onto 128
quadratic factors. The generator X acts by a twisted shift on each block. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace VCB
namespace NTT
open Finset
open scoped Fin.CommRing
abbrev R := Fin 3329
abbrev P := Fin 256 → R
abbrev S := Fin 7
abbrev Slot := Fin 128
def z (k : ℕ) : R := pkeZeta k
-- Begin loop extraction
def sourceZetas : Array Nat := #[
  1, 1729, 2580, 3289, 2642, 630, 1897, 848,
  1062, 1919, 193, 797, 2786, 3260, 569, 1746,
  296, 2447, 1339, 1476, 3046, 56, 2240, 1333,
  1426, 2094, 535, 2882, 2393, 2879, 1974, 821,
  289, 331, 3253, 1756, 1197, 2304, 2277, 2055,
  650, 1977, 2513, 632, 2865, 33, 1320, 1915,
  2319, 1435, 807, 452, 1438, 2868, 1534, 2402,
  2647, 2617, 1481, 648, 2474, 3110, 1227, 910,
  17, 2761, 583, 2649, 1637, 723, 2288, 1100,
  1409, 2662, 3281, 233, 756, 2156, 3015, 3050,
  1703, 1651, 2789, 1789, 1847, 952, 1461, 2687,
  939, 2308, 2437, 2388, 733, 2337, 268, 641,
  1584, 2298, 2037, 3220, 375, 2549, 2090, 1645,
  1063, 319, 2773, 757, 2099, 561, 2466, 2594,
  2804, 1092, 403, 1026, 1143, 2150, 2775, 886,
  1722, 1212, 1874, 1029, 2110, 2935, 885, 2154]
-- End loop extraction
theorem source_zetas : ∀ i : Fin 128, sourceZetas[i.val]? = some (z i.val).val := by
  decide +kernel

def gamma (l j : ℕ) : R :=
  if l = 256 then -1 else
  if j % 2 = 0 then z (128 / l + j / 2) else -z (128 / l + j / 2)

def read (p : P) (k : ℕ) := p ⟨k % 256, Nat.mod_lt _ (by decide)⟩

theorem span_cases (s : S) : pkeSpan s = 2 ∨ pkeSpan s = 4 ∨ pkeSpan s = 8 ∨
    pkeSpan s = 16 ∨ pkeSpan s = 32 ∨ pkeSpan s = 64 ∨ pkeSpan s = 128 := by
  revert s
  decide

theorem sub_eq (a b : R) : pkeSubCoeff a b = a - b := by
  apply Fin.ext
  simp only [pkeSubCoeff, pkeQ, Fin.sub_def]
  omega

theorem inverse_tables :
    ∀ s : S, ∀ j : Slot, j.val < 128 / pkeSpan s →
      z (256 / pkeSpan s - 1 - j.val) * z (128 / pkeSpan s + j.val) = -1 := by
  decide +kernel

theorem square_tables :
    ∀ s : S, ∀ j : Slot, j.val < 128 / pkeSpan s →
      gamma (2 * pkeSpan s) j.val =
        z (128 / pkeSpan s + j.val) * z (128 / pkeSpan s + j.val) := by
  decide +kernel

def layer (inv : Bool) (s : S) (p : P) : P :=
  ((List.finRange 128).map (pkeOpAt inv s)).foldl pkeSpecStep p

def pair (op : PKEOp) (p : P) : R × R := (p op.lo, p op.hi)
def result (op : PKEOp) (v : R × R) : R × R :=
  if op.inverse then pkeInvButterfly op.twiddle v.1 v.2
  else pkeButterfly op.twiddle v.1 v.2

theorem separate (d : Bool) (s : S) (i k : Slot) (ne : k ≠ i) :
    let a := pkeOpAt d s i
    let b := pkeOpAt d s k
    a.lo ≠ b.lo ∧ a.lo ≠ b.hi ∧ a.hi ≠ b.lo ∧ a.hi ≠ b.hi := by
  simp only [pkeOpAt, pkeLeft, ne_eq, Fin.ext_iff]
  have : k.val ≠ i.val := fun h => ne (Fin.ext h)
  rcases span_cases s with h|h|h|h|h|h|h <;> rw [h] <;> omega

theorem observe (d : Bool) (s : S) (i : Slot) (xs : List Slot)
    (nd : xs.Nodup) (p : P) :
    let op := pkeOpAt d s i
    pair op ((xs.map (pkeOpAt d s)).foldl pkeSpecStep p) =
      if i ∈ xs then result op (pair op p) else pair op p := by
  induction xs generalizing p with
  | nil => simp
  | cons k xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.foldl_cons, ih ht, List.mem_cons]
    by_cases h : k = i
    · subst k
      have sep := (pkeOpAt d s i).separate
      simp [hn, pair, result, pkeSpecStep, Ne.symm sep]
      split <;> rfl
    · obtain ⟨a,b,c,e⟩ := separate d s i k h
      have same : pair (pkeOpAt d s i) (pkeSpecStep p (pkeOpAt d s k)) =
          pair (pkeOpAt d s i) p := by simp [pair, pkeSpecStep, a,b,c,e]
      rw [same]
      simp [Ne.symm h]

theorem layer_pair (d : Bool) (s : S) (j r : ℕ) (hj : j < 128 / pkeSpan s)
    (hr : r < pkeSpan s) (p : P) :
    let l := pkeSpan s
    let a := 2*l*j+r
    let x := read p a
    let y := read p (a+l)
    (read (layer d s p) a, read (layer d s p) (a+l)) =
      if d then (x+y, z (256/l-1-j)*(y-x))
      else (x+z (128/l+j)*y, x-z (128/l+j)*y) := by
  have facts : pkeSpan s * j + r < 128 ∧
      (pkeSpan s * j + r) / pkeSpan s = j ∧
      pkeLeft (pkeSpan s) (pkeSpan s * j + r) = 2*pkeSpan s*j+r ∧
      2*pkeSpan s*j+r+pkeSpan s < 256 := by
    unfold pkeLeft
    rcases span_cases s with h|h|h|h|h|h|h <;> rw [h] at hj hr ⊢ <;> omega
  let i : Slot := ⟨pkeSpan s * j + r, facts.1⟩
  let op := pkeOpAt d s i
  have obs : pair op (layer d s p) = result op (pair op p) := by
    simpa only [List.mem_finRange, if_true] using
      observe d s i (List.finRange 128) (List.nodup_finRange _) p
  have lo : op.lo.val = 2*pkeSpan s*j+r := facts.2.2.1
  have hi : op.hi.val = 2*pkeSpan s*j+r+pkeSpan s := congrArg (· + pkeSpan s) lo
  have a (v : P) : read v (2*pkeSpan s*j+r) = v op.lo := by
    rw [← lo]; unfold read; simp [Nat.mod_eq_of_lt (show op.lo.val < 256 from op.lo.isLt)]
  have b (v : P) : read v (2*pkeSpan s*j+r+pkeSpan s) = v op.hi := by
    rw [← hi]; unfold read; simp [Nat.mod_eq_of_lt (show op.hi.val < 256 from op.hi.isLt)]
  have tw : op.twiddle = z (if d then 256/pkeSpan s-1-j else 128/pkeSpan s+j) := by
    change z (pkeTableIndex d (pkeSpan s) (pkeSpan s * j + r)) = _
    rw [pkeTableIndex, facts.2.1]
  dsimp only
  rw [b, b p, a, a p]
  change pair op (layer d s p) = _
  rw [obs]
  unfold result pair
  rw [tw, show op.inverse = d from rfl]
  cases d <;> simp only [Bool.false_eq_true, if_false, if_true, pkeInvButterfly, pkeButterfly, sub_eq]
  all_goals rfl

theorem blocks_ext (s : S) {p q : P}
    (h : ∀ j r, j < 128 / pkeSpan s → r < pkeSpan s →
      let k := 2*pkeSpan s*j+r
      read p k = read q k ∧ read p (k+pkeSpan s) = read q (k+pkeSpan s)) : p = q := by
  funext i
  let l := pkeSpan s
  have bounds : i.val / (2*l) < 128 / l ∧ i.val % l < l ∧
      (i.val = 2*l*(i.val/(2*l))+i.val%l ∨ i.val = 2*l*(i.val/(2*l))+i.val%l+l) := by
    unfold l
    rcases span_cases s with e|e|e|e|e|e|e <;> rw [e] <;> omega
  have H := h _ _ bounds.1 bounds.2.1
  suffices read p i.val = read q i.val by simpa [read, Nat.mod_eq_of_lt i.isLt] using this
  rcases bounds.2.2 with e|e
  · rw [e]; exact H.1
  · rw [e]; exact H.2

theorem forward_pair (s : S) (j r : ℕ) (hj : j < 128 / pkeSpan s)
    (hr : r < pkeSpan s) (p : P) :
    let l := pkeSpan s
    let k := 2*l*j+r
    let t := z (128/l+j)
    read (layer false s p) k = read p k + t * read p (k+l) ∧
    read (layer false s p) (k+l) = read p k - t * read p (k+l) :=
  Prod.mk.inj (layer_pair false s j r hj hr p)

def tab (f : ℕ → R) : P := fun i => f i.val
theorem at_tab (f : ℕ → R) {k : ℕ} (hk : k < 256) : read (tab f) k = f k := by
  simp only [read, tab, Nat.mod_eq_of_lt hk]

def shift (l : ℕ) (p : P) := tab fun k =>
  if k % l = 0 then gamma l (k/l) * read p (k+l-1) else read p (k-1)
def unitRow (l : ℕ) := tab fun k => if k % l = 0 then 1 else 0
def scale (a : R) (p : P) : P := fun i => a * p i

theorem cancel_layer (s : S) (p : P) (c : R) :
    layer true s (scale c (layer false s p)) = scale (2*c) p := by
  apply blocks_ext s
  intro j r hj hr
  have h : j < 128 := by
    rcases span_cases s with e|e|e|e|e|e|e <;> rw [e] at hj <;> omega
  have hz := inverse_tables s ⟨j,h⟩ hj
  dsimp only at hz
  obtain ⟨a,b⟩ := forward_pair s j r hj hr p
  have t (x : P) (d : R) (k : ℕ) : read (scale d x) k = d * read x k := rfl
  have H := layer_pair true s j r hj hr (scale c (layer false s p))
  simp only [if_true, Prod.mk.injEq, t, a, b] at H
  dsimp only
  rw [H.1,H.2,t,t]
  constructor
  · ring
  · let v := read p (2*pkeSpan s*j+r+pkeSpan s)
    calc
      _ = (-2 * c * v) * (z (256 / pkeSpan s - 1 - j) * z (128 / pkeSpan s + j)) := by
        unfold v; ring
      _ = _ := by rw [hz]; unfold v; ring

theorem offsets (s : S) (j r : ℕ) (hj : j < 128 / pkeSpan s) (hr : r < pkeSpan s) :
    let l := pkeSpan s
    let k := 2*l*j+r
    k < 256 ∧ k+l < 256 ∧ k % (2*l) = r ∧ (k+l) % (2*l) = r+l ∧
    k % l = r ∧ (k+l) % l = r ∧ k / (2*l) = j ∧ k/l = 2*j ∧ (k+l)/l = 2*j+1 := by
  dsimp only
  rcases span_cases s with e|e|e|e|e|e|e <;> rw [e] at hr hj ⊢ <;> omega

theorem layer_unit (s : S) :
    layer false s (unitRow (2*pkeSpan s)) = unitRow (pkeSpan s) := by
  apply blocks_ext s
  intro j r hj hr
  obtain ⟨h,h',u,v,w,x,_⟩ := offsets s j r hj hr
  obtain ⟨a,b⟩ := forward_pair s j r hj hr (unitRow (2*pkeSpan s))
  dsimp only
  rw [a,b]
  unfold unitRow
  rw [at_tab _ h, at_tab _ h', at_tab _ h, at_tab _ h', u,v,w,x]
  rw [if_neg (show r + pkeSpan s ≠ 0 by omega)]
  simp

theorem layer_shift (s : S) (p : P) :
    layer false s (shift (2*pkeSpan s) p) = shift (pkeSpan s) (layer false s p) := by
  apply blocks_ext s
  intro j r hj hr
  obtain ⟨h,h',u,v,w,x,y,lo,hi⟩ := offsets s j r hj hr
  obtain ⟨a,b⟩ := forward_pair s j r hj hr (shift (2*pkeSpan s) p)
  dsimp only
  rw [a,b]
  unfold shift
  rw [at_tab _ h, at_tab _ h', at_tab _ h, at_tab _ h', u,v,w,x,y,lo,hi]
  rw [if_neg (show r + pkeSpan s ≠ 0 by omega)]
  by_cases hr0 : r = 0
  · subst r
    have hj' : j < 128 := by
      rcases span_cases s with e|e|e|e|e|e|e <;> rw [e] at hj <;> omega
    have hl : pkeSpan s ≠ 256 := by
      rcases span_cases s with e|e|e|e|e|e|e <;> omega
    have hg := square_tables s ⟨j,hj'⟩ hj
    dsimp only at hg
    obtain ⟨c,d⟩ := forward_pair s j (pkeSpan s - 1) hj (by omega) p
    have hu : 2*pkeSpan s*j+pkeSpan s-1 = 2*pkeSpan s*j+(pkeSpan s-1) := by omega
    have hv : 2*pkeSpan s*j+2*pkeSpan s-1 =
        2*pkeSpan s*j+(pkeSpan s-1)+pkeSpan s := by omega
    have hw : 2*pkeSpan s*j+pkeSpan s+pkeSpan s-1 =
        2*pkeSpan s*j+(pkeSpan s-1)+pkeSpan s := by omega
    simp only [Nat.add_zero, if_true, hg, hu, hv, hw, c, d]
    have ga : gamma (pkeSpan s) (2*j) = z (128/pkeSpan s+j) := by
      simp [gamma, hl]
    have gb : gamma (pkeSpan s) (2*j+1) = -z (128/pkeSpan s+j) := by
      rw [gamma, if_neg hl, if_neg (by omega), show (2*j+1)/2=j by omega]
    rw [ga,gb]
    constructor <;> ring
  · obtain ⟨c,d⟩ := forward_pair s j (r-1) hj (by omega) p
    have hu : 2*pkeSpan s*j+r-1 = 2*pkeSpan s*j+(r-1) := by omega
    have hv : 2*pkeSpan s*j+r+pkeSpan s-1 =
        2*pkeSpan s*j+(r-1)+pkeSpan s := by omega
    simp only [if_neg hr0, hu, hv, c, d, and_self]

def mix (a : R) (p q : P) : P := fun i => a*p i+q i

theorem layer_mix (s : S) (a : R) (p q : P) :
    layer false s (mix a p q) = mix a (layer false s p) (layer false s q) := by
  apply blocks_ext s
  intro j r hj hr
  have m (v w : P) (k : ℕ) : read (mix a v w) k = a*read v k+read w k := rfl
  obtain ⟨u,v⟩ := forward_pair s j r hj hr (mix a p q)
  obtain ⟨x,y⟩ := forward_pair s j r hj hr p
  obtain ⟨l,t⟩ := forward_pair s j r hj hr q
  dsimp only
  simp only [u,v,m,x,y,l,t]
  constructor <;> ring

def run (d : Bool) (ss : List S) (p : P) := ss.foldl (fun v s => layer d s v) p

theorem flatten (d : Bool) (ss : List S) (p : P) :
    (ss.flatMap fun s => (List.finRange 128).map (pkeOpAt d s)).foldl pkeSpecStep p =
    run d ss p := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih => rw [List.flatMap_cons, List.foldl_append, ih]; rfl

def fwd (p : P) : P := pkeTransform pkeCStep pkeCMul false p
def inv (p : P) : P := pkeTransform pkeCStep pkeCMul true p

theorem forward_run (p : P) : fwd p = run false [6,5,4,3,2,1,0] p := by
  unfold fwd
  rw [pkeTransform_sound]
  unfold pkeTransform pkeSchedule
  simp only [Bool.false_eq_true, if_false, flatten]
  rfl

theorem inverse_run (p : P) : inv p = scale 3303 (run true [0,1,2,3,4,5,6] p) := by
  unfold inv
  rw [pkeTransform_sound]
  unfold pkeTransform pkeSchedule
  simp only [if_true, flatten]
  rfl

theorem roundtrip (p : P) : inv (fwd p) = p := by
  rw [inverse_run, forward_run]
  simp only [run, List.foldl_cons, List.foldl_nil]
  have init (s : S) (v : P) : layer true s (layer false s v) = scale (2*1) v := by
    simpa only [show scale 1 = id by funext q i; simp [scale], id_eq] using cancel_layer s v 1
  rw [init]
  simp only [cancel_layer]
  funext i
  change (3303 : R) * (_ * p i) = p i
  rw [← mul_assoc, show (3303 : R) * (2*(2*(2*(2*(2*(2*(2*1))))))) = 1 by decide, one_mul]

theorem forward_mix (a : R) (p q : P) :
    fwd (mix a p q) = mix a (fwd p) (fwd q) := by
  simp only [forward_run, run, List.foldl_cons, List.foldl_nil, layer_mix]

theorem forward_unit : fwd (unitRow 256) = unitRow 2 := by
  rw [forward_run]
  simp only [run, List.foldl_cons, List.foldl_nil]
  rw [show 256 = 2*pkeSpan 6 from rfl, layer_unit]
  rw [show pkeSpan 6 = 2*pkeSpan 5 from rfl, layer_unit]
  rw [show pkeSpan 5 = 2*pkeSpan 4 from rfl, layer_unit]
  rw [show pkeSpan 4 = 2*pkeSpan 3 from rfl, layer_unit]
  rw [show pkeSpan 3 = 2*pkeSpan 2 from rfl, layer_unit]
  rw [show pkeSpan 2 = 2*pkeSpan 1 from rfl, layer_unit]
  rw [show pkeSpan 1 = 2*pkeSpan 0 from rfl, layer_unit]
  rfl

theorem forward_shift (p : P) : fwd (shift 256 p) = shift 2 (fwd p) := by
  rw [forward_run, forward_run]
  simp only [run, List.foldl_cons, List.foldl_nil]
  rw [show 256 = 2*pkeSpan 6 from rfl, layer_shift]
  rw [show pkeSpan 6 = 2*pkeSpan 5 from rfl, layer_shift]
  rw [show pkeSpan 5 = 2*pkeSpan 4 from rfl, layer_shift]
  rw [show pkeSpan 4 = 2*pkeSpan 3 from rfl, layer_shift]
  rw [show pkeSpan 3 = 2*pkeSpan 2 from rfl, layer_shift]
  rw [show pkeSpan 2 = 2*pkeSpan 1 from rfl, layer_shift]
  rw [show pkeSpan 1 = 2*pkeSpan 0 from rfl, layer_shift]
  rfl

/-- Multiplication in each quadratic factor, in the order used by multiply_ntt. -/
def base (p q : P) := tab fun k =>
  let j := k / 2
  let a := read p (2*j)
  let b := read p (2*j+1)
  let c := read q (2*j)
  let d := read q (2*j+1)
  if k%2 = 0 then a*c + gamma 2 j*b*d else a*d + b*c

theorem base_machine (p q : P) (j : ℕ) (h : j < 128) :
    let a := read p (2*j)
    let b := read p (2*j+1)
    let c := read q (2*j)
    let d := read q (2*j+1)
    let t := gamma 2 j
    let even := pkeCModAdd (pkeCMul a c) (pkeCMul (pkeCMul t b) d)
    let odd := pkeReduce (a.val * d.val + b.val * c.val)
    (even.val, odd) = ((read (base p q) (2*j)).val, (read (base p q) (2*j+1)).val) := by
  dsimp only
  rw [pkeBaseMul_sound]
  unfold base
  rw [at_tab _ (by omega : 2*j < 256), at_tab _ (by omega : 2*j+1 < 256)]
  simp only [show 2*j/2=j by omega, show (2*j+1)/2=j by omega,
    if_pos (show 2*j%2=0 by omega), if_neg (show (2*j+1)%2 ≠ 0 by omega), Fin.val_add,
    Fin.val_mul, Nat.mod_mul_mod, Nat.mod_add_mod, Nat.add_mod_mod]
  rfl

theorem base_mix (a : R) (p q v : P) :
    base (mix a p q) v = mix a (base p v) (base q v) := by
  funext i
  simp only [mix, base, read, tab]
  split <;> ring

theorem base_zero (p : P) : base 0 p = 0 := by
  funext i
  simp [base, read, tab]

theorem base_unit (q : P) : base (unitRow 2) q = q := by
  funext i
  simp only [base, unitRow, tab, read, Nat.mod_eq_of_lt (by omega : 2*(i.val/2)<256),
    Nat.mod_eq_of_lt (by omega : 2*(i.val/2)+1<256),
    if_pos (by omega : 2*(i.val/2)%2=0), if_neg (by omega : (2*(i.val/2)+1)%2 ≠ 0),
    one_mul, mul_zero, zero_mul, add_zero]
  split <;> congr 1 <;> apply Fin.ext <;> simp only <;> omega

theorem base_shift (p q : P) : base (shift 2 p) q = shift 2 (base p q) := by
  funext i
  let k := i.val
  let j := k / 2
  have ha : 2*j < 256 := by unfold j k; omega
  have hb : 2*j+1 < 256 := by omega
  have h1 : read (shift 2 p) (2*j) = gamma 2 j * read p (2*j+1) := by
    unfold shift
    rw [at_tab _ ha, if_pos (by omega), show 2*j/2=j by omega, show 2*j+2-1=2*j+1 by omega]
  have h2 : read (shift 2 p) (2*j+1) = read p (2*j) := by
    unfold shift
    rw [at_tab _ hb, if_neg (by omega)]
    rfl
  have h3 : read (base p q) (2*j) =
      read p (2*j)*read q (2*j) + gamma 2 j*read p (2*j+1)*read q (2*j+1) := by
    unfold base
    rw [at_tab _ ha]
    simp only [if_pos (by omega : 2*j%2=0), show 2*j/2=j by omega]
  have h4 : read (base p q) (2*j+1) =
      read p (2*j)*read q (2*j+1) + read p (2*j+1)*read q (2*j) := by
    unfold base
    rw [at_tab _ hb]
    simp only [if_neg (by omega : (2*j+1)%2 ≠ 0), show (2*j+1)/2=j by omega]
  change (if k%2 = 0 then read (shift 2 p) (2*j)*read q (2*j) +
    gamma 2 j*read (shift 2 p) (2*j+1)*read q (2*j+1)
    else read (shift 2 p) (2*j)*read q (2*j+1) + read (shift 2 p) (2*j+1)*read q (2*j)) =
    if k%2 = 0 then gamma 2 j * read (base p q) (k+2-1) else read (base p q) (k-1)
  rw [h1,h2]
  split
  · rw [show k+2-1=2*j+1 by unfold j; omega,h4]; ring
  · rw [show k-1=2*j by unfold j; omega,h3]; ring

def rot : ℕ → P → P
  | 0, p => p
  | n+1, p => shift 256 (rot n p)

theorem rotate_index (n : ℕ) (hn : n < 256) (p : P) (k : ℕ) (hk : k < 256) :
    read (rot n p) k =
    if n ≤ k then read p (k-n) else -read p (256+k-n) := by
  induction n generalizing k with
  | zero => simp [rot]
  | succ n ih =>
    rw [rot, shift, at_tab _ hk, Nat.mod_eq_of_lt hk]
    by_cases h : k = 0
    · subst k
      rw [if_pos rfl, ih (by omega) _ (by omega), if_pos (by omega), if_neg (by omega),
        show 0+256-1-n = 256+0-(n+1) by omega]
      simp [gamma]
    · rw [if_neg h, ih (by omega) _ (by omega), show k-1-n = k-(n+1) by omega,
        show 256+(k-1)-n = 256+k-(n+1) by omega]
      split <;> split <;> first | rfl | omega

theorem delta (i k : Fin 256) :
    rot i.val (unitRow 256) k = if i = k then 1 else 0 := by
  have h := rotate_index i.val i.isLt (unitRow 256) k.val k.isLt
  rw [show read (rot i.val (unitRow 256)) k.val = rot i.val (unitRow 256) k by
    simp [read, Nat.mod_eq_of_lt k.isLt]] at h
  rw [h]
  unfold unitRow
  split
  · rw [at_tab _ (by omega : k.val-i.val < 256), Nat.mod_eq_of_lt (by omega : k.val-i.val < 256)]
    split <;> split <;> first | rfl | (simp_all only [Fin.ext_iff]; omega)
  · rw [at_tab _ (by omega : 256+k.val-i.val < 256), Nat.mod_eq_of_lt (by omega : 256+k.val-i.val < 256),
      if_neg (by omega), if_neg (by omega), neg_zero]

theorem rotate_mul (n : ℕ) (q : P) :
    fwd (rot n q) = base (fwd (rot n (unitRow 256))) (fwd q) := by
  induction n with
  | zero => rw [rot,rot,forward_unit,base_unit]
  | succ n ih => rw [rot,rot,forward_shift,forward_shift,ih,base_shift]

theorem forward_zero : fwd 0 = 0 := by
  have h := forward_mix 1 0 0
  rw [show mix 1 0 0 = 0 by funext i; simp [mix]] at h
  funext i
  have hi := congrFun h i
  simp [mix] at hi
  exact hi

def expansion (p q : P) (is : Finset (Fin 256)) : P :=
  fun k => ∑ i ∈ is, p i * rot i.val q k

theorem expand_product (p q : P) (is : Finset (Fin 256)) :
    fwd (expansion p q is) = base (fwd (expansion p (unitRow 256) is)) (fwd q) := by
  induction is using Finset.induction_on with
  | empty =>
    have nil (x : P) : expansion p x ∅ = 0 := by funext; simp [expansion]
    rw [nil,nil,forward_zero,base_zero]
  | @insert i is hi ih =>
    have step (x : P) : expansion p x (insert i is) =
        mix (p i) (rot i.val x) (expansion p x is) := by
      funext k; simp [mix, expansion, Finset.sum_insert hi]
    rw [step, step, forward_mix, forward_mix, ih, rotate_mul i.val q, base_mix]

/-- Coefficient k of the schoolbook product modulo X^256+1.
Terms with i > k cross the boundary exactly once and change sign. -/
def negacyclic (p q : P) : P := fun k =>
  ∑ i : Fin 256, p i *
    (if i.val ≤ k.val then read q (k.val-i.val) else -read q (256+k.val-i.val))

theorem ntt_convolution (p q : P) :
    inv (base (fwd p) (fwd q)) = negacyclic p q := by
  have h : expansion p (unitRow 256) univ = p := by
    funext k
    simp [expansion, delta, mul_ite]
  have e : expansion p q univ = negacyclic p q := by
    funext k
    unfold expansion negacyclic
    apply Finset.sum_congr rfl
    intro i _
    have hi := rotate_index i.val i.isLt q k.val k.isLt
    rw [show read (rot i.val q) k.val = rot i.val q k by simp [read,Nat.mod_eq_of_lt k.isLt]] at hi
    rw [hi]
  have t := expand_product p q univ
  rw [h,e] at t
  rw [← t, roundtrip]

def buffered (d : Bool) (p : P) : P :=
  let v := ((pkeSchedule d).foldl pkeWritePair (Vector.ofFn p)).get
  if d then pkeScale pkeCMul v else v

theorem buffered_eq (d : Bool) (p : P) :
    buffered d p = pkeTransform pkeCStep pkeCMul d p := by
  have h : (Vector.ofFn p).get = p := by
    funext i
    exact Vector.getElem_ofFn (f := p) i.isLt
  unfold buffered pkeTransform
  rw [pkeBuffer_refines, h, show pkeCStep = pkeSpecStep from
    funext fun a => funext (pkeStep_sound a)]

/-- Canonical representatives of the stored pair. The equality below also shows
the natural-number results already fit, before constructing a Fin. -/
def baseWords (p q : P) (k : ℕ) : ℕ :=
  let j := k / 2
  let a := read p (2*j)
  let b := read p (2*j+1)
  let c := read q (2*j)
  let d := read q (2*j+1)
  let t := gamma 2 j
  if k%2 = 0 then (pkeCModAdd (pkeCMul a c) (pkeCMul (pkeCMul t b) d)).val
  else pkeReduce (a.val*d.val+b.val*c.val)

theorem stored_word (p q : P) (k : Fin 256) : baseWords p q k.val = (base p q k).val := by
  obtain ⟨e,o⟩ := Prod.mk.inj (base_machine p q (k.val/2) (by omega))
  unfold baseWords
  split
  · rw [e, show 2*(k.val/2) = k.val by omega]
    simp [read, Nat.mod_eq_of_lt k.isLt]
  · rw [o, show 2*(k.val/2)+1 = k.val by omega]
    simp [read, Nat.mod_eq_of_lt k.isLt]

def storedBase (p q : P) : P := fun k =>
  ⟨baseWords p q k.val, by rw [stored_word]; exact (base p q k).isLt⟩

theorem buffer_convolution (p q : P) :
    buffered true (storedBase (buffered false p) (buffered false q)) = negacyclic p q := by
  have H : storedBase = base := by
    funext a b k
    exact Fin.ext (stored_word a b k)
  rw [H, buffered_eq, buffered_eq, buffered_eq]
  exact ntt_convolution p q
end NTT
end VCB

#print axioms VCB.NTT.source_zetas
#print axioms VCB.NTT.inverse_tables
#print axioms VCB.NTT.square_tables
#print axioms VCB.NTT.observe
#print axioms VCB.NTT.layer_pair
#print axioms VCB.NTT.cancel_layer
#print axioms VCB.NTT.layer_shift
#print axioms VCB.NTT.roundtrip
#print axioms VCB.NTT.forward_shift
#print axioms VCB.NTT.base_machine
#print axioms VCB.NTT.rotate_index
#print axioms VCB.NTT.ntt_convolution
#print axioms VCB.NTT.stored_word
#print axioms VCB.NTT.buffer_convolution
