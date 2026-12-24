import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# VCB-KEM v0.4 and the opt-in secret-mask profile, classical decapsulation

The conditional theorem takes query executions, their hit-mass contracts and
the MLWE hybrid bounds as inputs. It does not assert that the C implementation
or any fixed hash realizes those contracts. See docs/qrom.md and docs/psk.md.
-/
set_option autoImplicit false
noncomputable section
namespace VCB
open Finset

section Tables
variable {M C K : Type} [DecidableEq M] [DecidableEq C]

/-- Each column contains a private rejection entry and all public H entries. -/
abbrev Table (M C K : Type) := C → Option M → K

/-- At the challenge ciphertext the *entire column* stays ordinary. -/
def relabel (g : M → C) (dec : C → M) (star : C) (T : Table M C K) : Table M C K :=
  fun c j => if c ≠ star ∧ g (dec c) = c
             then T c (Equiv.swap none (some (dec c)) j) else T c j

theorem relabel_twice (g : M → C) (dec : C → M) (star : C) :
    Function.Involutive (relabel (K := K) g dec star) := by
  intro T
  funext c j
  unfold relabel
  split <;> simp_all

theorem relabel_bijective (g : M → C) (dec : C → M) (star : C) :
    Function.Bijective (relabel (K := K) g dec star) :=
  (relabel_twice g dec star).bijective

def answer (g : M → C) (star : C) (T : Table M C K) (m : M) (c : C) : K :=
  if c ≠ star ∧ g m = c then T c none else T c (some m)

def realDec (g : M → C) (dec : C → M) (T : Table M C K) (c : C) : K :=
  if g (dec c) = c then T c (some (dec c)) else T c none

/-- This equality also holds for imperfectly correct coins. -/
theorem dec_swap (g : M → C) (dec : C → M) (star c : C) (T : Table M C K)
    (hc : c ≠ star) :
    realDec g dec (relabel g dec star T) c = T c none := by
  by_cases ok : g (dec c) = c <;> simp [realDec, relabel, hc, ok]

theorem public_swap (g : M → C) (dec : C → M) (star : C) (T : Table M C K)
    (good : Function.LeftInverse dec g) (m : M) (c : C) :
    relabel g dec star T c (some m) = answer g star T m c := by
  by_cases hm : g m = c
  · subst c
    by_cases hs : g m = star <;> simp [relabel, answer, good m, hs]
  · simp only [answer, hm, and_false, if_false]
    unfold relabel
    split
    · next h =>
        have ne : m ≠ dec c := fun he => hm ((congrArg g he).trans h.2)
        rw [Equiv.swap_apply_of_ne_of_ne (x := some m) (a := none)
          (b := some (dec c)) (by simp) (by simp [ne])]
    · rfl

omit [DecidableEq M] in
/-- The simulator never conditions another message's answer at star on the challenge key. -/
theorem challenge_column (g : M → C) (star : C) (T : Table M C K) (m : M) :
    answer g star T m star = T star (some m) := by simp [answer]

omit [DecidableEq M] in
/-- Planting the coins and the challenge hash changes no other message row,
even if g has collisions after the return to ordinary coins. -/
theorem outside_row (g g' : M → C) (star : C) (T T' : Table M C K)
    (target : M) (hG : ∀ m, m ≠ target → g m = g' m)
    (hH : ∀ c m, m ≠ target → T c (some m) = T' c (some m))
    (hB : ∀ c, T c none = T' c none)
    (m : M) (ne : m ≠ target) (c : C) :
    answer g star T m c = answer g' star T' m c := by
  simp only [answer, hG m ne, hB, hH c m ne]

end Tables

/-- Two-outcome measurement on the final purified states.
Only the two orthogonal components on these two vectors are needed. -/
structure Readout (E : Type) [NormedAddCommGroup E] (u v : E) (p r : ℝ) where
  yes : E → E
  no : E → E
  left : ‖yes u‖ ^ 2 + ‖no u‖ ^ 2 = 1
  right : ‖yes v‖ ^ 2 + ‖no v‖ ^ 2 = 1
  split : dist (yes u) (yes v) ^ 2 + dist (no u) (no v) ^ 2 = dist u v ^ 2
  winLeft : p = ‖yes u‖ ^ 2
  winRight : r = ‖yes v‖ ^ 2

section Geometry
variable {E : Type} [NormedAddCommGroup E] {u v : E} {p r : ℝ}

theorem Readout.amplitude (m : Readout E u v p r) :
    √p ≤ √r + dist u v := by
  simp only [m.winLeft, m.winRight, Real.sqrt_sq (norm_nonneg _)]
  have h : dist (m.yes u) (m.yes v) ≤ dist u v := by
    apply le_of_sq_le_sq _ dist_nonneg
    linarith only [m.split, sq_nonneg (dist (m.no u) (m.no v))]
  have h' := (le_abs_self _).trans
    ((abs_norm_sub_norm_le (m.yes u) (m.yes v)).trans_eq
      (dist_eq_norm (m.yes u) (m.yes v)).symm)
  linarith only [h, h']

private theorem born_scalar (a b c d : ℝ)
    (ha : a ^ 2 + c ^ 2 = 1) (hb : b ^ 2 + d ^ 2 = 1) :
    (a ^ 2 - b ^ 2) ^ 2 ≤ (a - b) ^ 2 + (c - d) ^ 2 := by
  have eq : 2 * (a ^ 2 - b ^ 2) = (a - b) * (a + b) - (c - d) * (c + d) := by
    linarith
  have h : (a + b) ^ 2 + (c + d) ^ 2 ≤ 4 := by
    linarith [sq_nonneg (a - b), sq_nonneg (c - d)]
  have h' := mul_le_mul_of_nonneg_left h
    (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (c - d)))
  have e2 := congrArg (fun x : ℝ => x ^ 2) eq
  dsimp only at e2
  linarith only [h', e2, sq_nonneg ((a - b) * (c + d) + (c - d) * (a + b))]

theorem Readout.probability (m : Readout E u v p r) : |p - r| ≤ dist u v := by
  have aux (x y : E) : (‖x‖ - ‖y‖) ^ 2 ≤ dist x y ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x y |>.trans_eq
      (dist_eq_norm x y).symm) 2
  apply le_of_sq_le_sq _ dist_nonneg
  simp only [sq_abs, m.winLeft, m.winRight, ← m.split]
  exact (born_scalar _ _ _ _ m.left m.right).trans (add_le_add (aux _ _) (aux _ _))

end Geometry

/-- Two purified executions, with an identical start and isometric query steps.
The reference state minus its marked component is in the agreement subspace.
The mass contract concerns the reference execution only. -/
structure Trajectory (E : Type) [NormedAddCommGroup E] (q : ℕ) (p r : ℝ) where
  left : ℕ → E
  ref : ℕ → E
  hit : ℕ → E
  U : ℕ → E → E
  V : ℕ → E → E
  start : left 0 = ref 0
  stepU : ∀ i < q, left (i+1) = U i (left i)
  stepV : ∀ i < q, ref (i+1) = V i (ref i)
  isoU : ∀ i < q, Isometry (U i)
  isoV : ∀ i < q, Isometry (V i)
  agree : ∀ i < q, U i (ref i - hit i) = V i (ref i - hit i)
  measure : Readout E (left q) (ref q) p r

structure Hop (E : Type) [NormedAddCommGroup E] (q : ℕ) (guess p r : ℝ)
    extends Trajectory E q p r where
  mass : ∑ i ∈ range q, ‖hit i‖ ^ 2 ≤ (q : ℝ) * guess

/-- On computational basis amplitudes an XOR query is a permutation in
the answer register at each address. The remaining workspace is arbitrary. -/
theorem oracle_agreement {X Y Z : Type} (A B : X → Y ≃ Y)
    (marked : X → Prop) [DecidablePred marked]
    (eq : ∀ x, ¬marked x → A x = B x)
    (ψ : X → Y → Z → ℂ) :
    (fun x y z => ψ x (A x y) z - if marked x then ψ x (A x y) z else 0) =
    (fun x y z => ψ x (B x y) z - if marked x then ψ x (B x y) z else 0) := by
  funext x y z
  by_cases h : marked x
  · simp [h]
  · rw [eq x h]

namespace Hop
variable {E : Type} [NormedAddCommGroup E] {q : ℕ} {g p r : ℝ}

theorem travel (t : Hop E q g p r) (n : ℕ) (hn : n ≤ q) :
    dist (t.left n) (t.ref n) ≤ 2 * ∑ i ∈ range n, ‖t.hit i‖ := by
  induction n with
  | zero => simp [t.start]
  | succ n ih =>
    have hi : n < q := hn
    have step : dist (t.U n (t.ref n)) (t.V n (t.ref n)) ≤ 2 * ‖t.hit n‖ := by
      have h := dist_triangle (t.U n (t.ref n))
        (t.U n (t.ref n - t.hit n)) (t.V n (t.ref n))
      rw [(t.isoU n hi).dist_eq, t.agree n hi, (t.isoV n hi).dist_eq,
        dist_comm (t.ref n - t.hit n), dist_eq_norm (t.ref n), sub_sub_cancel] at h
      rw [two_mul]
      exact h
    rw [t.stepU n hi, t.stepV n hi, sum_range_succ, mul_add]
    apply (dist_triangle _ (t.U n (t.ref n)) _).trans
    rw [(t.isoU n hi).dist_eq]
    exact add_le_add (ih (Nat.le_of_lt hi)) step

theorem distance (t : Hop E q g p r) (hg : 0 ≤ g) :
    dist (t.left q) (t.ref q) ≤ 2 * q * √g := by
  have aux : ∑ i ∈ range q, ‖t.hit i‖ ≤ q * √g := by
    by_cases hz : g = 0
    · subst g
      have h := t.mass
      rw [mul_zero] at h
      have each := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖t.hit i‖)).mp
        (le_antisymm h (sum_nonneg fun i _ => sq_nonneg _))
      have z : ∑ i ∈ range q, ‖t.hit i‖ = 0 :=
        sum_eq_zero fun i hi => sq_eq_zero_iff.mp (each i hi)
      simp [z]
    have pos := Real.sqrt_pos.2 (lt_of_le_of_ne hg (Ne.symm hz))
    have point (i : ℕ) : (2 * √g) * ‖t.hit i‖ ≤ ‖t.hit i‖ ^ 2 + g := by
      linarith only [sq_nonneg (‖t.hit i‖ - √g), Real.sq_sqrt hg]
    have h := sum_le_sum (s := range q) (fun i _ => point i)
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [h, t.mass, congrArg (fun x : ℝ => (q : ℝ) * x) (Real.sq_sqrt hg)]
  rw [mul_assoc]
  exact (t.travel q le_rfl).trans (mul_le_mul_of_nonneg_left aux (by norm_num))

theorem probability (t : Hop E q g p r) (hg : 0 ≤ g) :
    |p - r| ≤ 2 * q * √g := t.measure.probability.trans (t.distance hg)

theorem amplitude (t : Hop E q g p r) (hg : 0 ≤ g) :
    √p ≤ √r + 2 * q * √g :=
  t.measure.amplitude.trans (add_le_add le_rfl (t.distance hg))

end Hop

/-- A tagged query has just one seed family. The hidden seeds may coincide.
The weights are the measured marginal of the independent reference query. -/
theorem tagged_seed_mass {S : Type} [Fintype S] [Nonempty S]
    (wd ws wr : S → ℝ)
    (mass : (∑ z, wd z) + (∑ z, ws z) + (∑ z, wr z) ≤ 1) :
    (∑ d : S, ∑ s : S, ∑ r : S, (wd d + ws s + wr r)) /
      (Fintype.card S : ℝ)^3 ≤ 1 / (Fintype.card S : ℝ) := by
  have hc : 0 < (Fintype.card S : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) hc]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left mass (pow_nonneg hc.le 3)]

/-- Last hybrid: conditional on a view independent of a uniform message,
the output subdistribution on messages can include an abort. -/
theorem blind_guess {M : Type} [Fintype M] (guess : M → ℝ)
    (mass : ∑ m, guess m ≤ 1) :
    (∑ m, guess m) / (Fintype.card M : ℝ) ≤ 1 / (Fintype.card M : ℝ) :=
  div_le_div_of_nonneg_right mass (by positivity)

/-- M is the message, W is the uniform pre-compression vector. A message
translation is a permutation. The output distribution can include abstention.
The function 'out' absorbs arbitrary common postprocessing, including lossy
compression, auxiliary randomness and the extractor's final measurement. -/
theorem masked_guess {M W : Type} [Fintype M] [Fintype W] [Nonempty W]
    (shift : M → W ≃ W) (out : W → M → ℝ)
    (mass : ∀ w, ∑ m, out w m ≤ 1) :
    ((∑ m, ∑ w, out (shift m w) m) / (Fintype.card W : ℝ)) /
      (Fintype.card M : ℝ) ≤ 1 / (Fintype.card M : ℝ) := by
  have eq (m : M) : (∑ w, out (shift m w) m) = ∑ w, out w m :=
    Equiv.sum_comp (shift m) (fun w => out w m)
  simp_rw [eq]
  rw [sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity), one_mul]
  simpa using (sum_le_sum (s := univ) (fun w _ => mass w))

/-- Reference queries can depend on the key and the good table. Conditional
on that view, the fresh marking probabilities have a common envelope cap. -/
theorem marked_mass {M : Type} [Fintype M] (w bad : M → ℝ) (cap : ℝ)
    (hw : ∀ m, 0 ≤ w m) (hs : ∑ m, w m ≤ 1)
    (hc : 0 ≤ cap) (hb : ∀ m, bad m ≤ cap) :
    ∑ m, w m * bad m ≤ cap := by
  calc
    _ ≤ ∑ m, w m * cap := sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hb m) (hw m)
    _ = (∑ m, w m) * cap := (sum_mul ..).symm
    _ ≤ cap := by simpa using mul_le_mul_of_nonneg_right hs hc

structure Budget where
  g : ℕ
  h : ℕ
  j : ℕ
  d : ℕ
  rs : ℕ
  x : ℕ

def Budget.realG (q : Budget) := q.g + q.d + 1
def Budget.simG (q : Budget) := q.g + 2 * q.h + 1
def Budget.rows (q : Budget) := q.g + q.h
def Budget.privateCalls (q : Budget) := q.rs + q.x + 2 * (4 + 4 + 84) * q.h

def mu : ℝ := 1 / 2^256
def correctness : ℝ := 1 / 2^342

/-- For each reference slot the measured address weights are independent of the
three erased seeds. Their joint mass is one subdistribution across all tags. -/
structure Seeds (E : Type) [NormedAddCommGroup E] (q : ℕ) (p r : ℝ)
    extends Trajectory E q p r where
  S : Type
  [fs : Fintype S]
  [ns : Nonempty S]
  size : Fintype.card S = 2^256
  wd : ℕ → S → ℝ
  ws : ℕ → S → ℝ
  wr : ℕ → S → ℝ
  tags : ∀ i < q, (∑ z, wd i z) + (∑ z, ws i z) + (∑ z, wr i z) ≤ 1
  erased : ∀ i < q, ‖hit i‖ ^ 2 ≤
    (∑ d : S, ∑ s : S, ∑ v : S, (wd i d + ws i s + wr i v)) / (Fintype.card S : ℝ)^3

def Seeds.toHop {E : Type} [NormedAddCommGroup E] {q : ℕ} {p r : ℝ}
    (t : Seeds E q p r) : Hop E q mu p r :=
  { t.toTrajectory with
    mass := by
      letI := t.fs
      letI := t.ns
      have each (i : ℕ) (hi : i ∈ range q) : ‖t.hit i‖ ^ 2 ≤ mu := by
        have h := mem_range.mp hi
        have b := (t.erased i h).trans (tagged_seed_mass _ _ _ (t.tags i h))
        rw [t.size, Nat.cast_pow, Nat.cast_ofNat] at b
        exact b
      simpa using sum_le_sum each }

/-- Data needed to discharge the final ideal hybrid. -/
structure Terminal (p : ℝ) where
  M : Type
  W : Type
  [fm : Fintype M]
  [fw : Fintype W]
  [nw : Nonempty W]
  size : Fintype.card M = 2^256
  shift : M → W ≃ W
  out : W → M → ℝ
  mass : ∀ w, ∑ m, out w m ≤ 1
  law : p = ((∑ m, ∑ w, out (shift m w) m) / (Fintype.card W : ℝ)) /
    (Fintype.card M : ℝ)

theorem Terminal.upper {p : ℝ} (t : Terminal p) : p ≤ mu := by
  letI := t.fm
  letI := t.fw
  letI := t.nw
  have h := masked_guess t.shift t.out t.mass
  rw [← t.law, t.size, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

def certificate : ℝ := 14354996873342744723274 / 2^416

theorem certificate_rounding : certificate < correctness := by
  unfold certificate correctness
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
    show (2 : ℝ)^416 = 2^74 * 2^342 from pow_add _ 74 342]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

/-- Average the *per-key* envelope only after bounding every conditional
reference query. Ω includes the sampling oracle. The probabilistic derivation
of the certificate is an explicit assumption, not a Lean arithmetic axiom. -/
structure GoodCoins (E : Type) [NormedAddCommGroup E] (q : ℕ) (p r : ℝ)
    extends Trajectory E q p r where
  Ω : Type
  M : Type
  [fo : Fintype Ω]
  [fm : Fintype M]
  weight : Ω → ℝ
  cap : Ω → ℝ
  bad : Ω → M → ℝ
  w : ℕ → Ω → M → ℝ
  weights : ∀ k, 0 ≤ weight k
  caps : ∀ k, 0 ≤ cap k
  envelope : ∀ k m, bad k m ≤ cap k
  average : ∑ k, weight k * cap k ≤ certificate
  nonnegative : ∀ i < q, ∀ k m, 0 ≤ w i k m
  queries : ∀ i < q, ∀ k, ∑ m, w i k m ≤ 1
  fresh : ∀ i < q, ‖hit i‖ ^ 2 ≤
    ∑ k, weight k * ∑ m, w i k m * bad k m

def GoodCoins.toHop {E : Type} [NormedAddCommGroup E] {q : ℕ} {p r : ℝ}
    (t : GoodCoins E q p r) : Hop E q correctness p r :=
  { t.toTrajectory with
    mass := by
      letI := t.fo
      letI := t.fm
      have each (i : ℕ) (hi : i ∈ range q) : ‖t.hit i‖ ^ 2 ≤ correctness := by
        have h := mem_range.mp hi
        refine (t.fresh i h).trans (le_trans ?_ (t.average.trans certificate_rounding.le))
        exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (marked_mass (t.w i k) (t.bad k) (t.cap k) (t.nonnegative i h k)
            (t.queries i h k) (t.caps k) (t.envelope k)) (t.weights k)
      simpa using sum_le_sum each }

/-- The 84 steps are distributional gaps, as is the joint 88-row step. -/
theorem direct_ow (p : ℕ → ℝ) (a b : ℝ)
    (columns : ∀ i < 84, |p i - p (i+1)| ≤ a)
    (joint : |p 84 - p 85| ≤ b) (terminal : p 85 ≤ mu) :
    p 0 ≤ mu + 84 * a + b := by
  have col (n : ℕ) (hn : n ≤ 84) : p 0 ≤ p n + n * a := by
    induction n with
    | zero => simp
    | succ i ih =>
      have hi : i < 84 := hn
      rw [Nat.cast_succ]
      linarith only [ih hi.le, (le_abs_self _).trans (columns i hi)]
  have h := col 84 le_rfl
  norm_num at h
  linarith only [h, terminal, (le_abs_self _).trans joint]

/-- The explicit 84-plus-one MLWE hybrid.  The values `alpha4` and `alpha88`
are the output-probability advantages of the concrete distinguishers produced
by the reduction.  No hardness estimate is hidden in this theorem. -/
structure MLWEHybrid where
  p : ℕ → ℝ
  alpha4 : ℝ
  alpha88 : ℝ
  alpha4_nonneg : 0 ≤ alpha4
  alpha88_nonneg : 0 ≤ alpha88
  single : ∀ i < 84, |p i - p (i+1)| ≤ alpha4
  joint : |p 84 - p 85| ≤ alpha88

theorem MLWEHybrid.gap (h : MLWEHybrid) :
    |h.p 0 - h.p 85| ≤ 84 * h.alpha4 + h.alpha88 := by
  have path : ∀ n ≤ 84, |h.p 0 - h.p n| ≤ n * h.alpha4 := by
    intro n hn
    induction n with
    | zero => simp
    | succ i ih =>
      have hi : i < 84 := hn
      have step := abs_sub_le (h.p 0) (h.p i) (h.p (i + 1))
      have ih' := ih (Nat.le_of_lt hi)
      calc
        |h.p 0 - h.p (i + 1)| ≤ |h.p 0 - h.p i| + |h.p i - h.p (i + 1)| := step
        _ ≤ (i : ℝ) * h.alpha4 + h.alpha4 :=
          add_le_add ih' (h.single i hi)
        _ = ((i + 1 : ℕ) : ℝ) * h.alpha4 := by
          norm_num [Nat.cast_add, Nat.cast_one]
          ring
  have hp := path 84 le_rfl
  calc
    |h.p 0 - h.p 85| ≤ |h.p 0 - h.p 84| + |h.p 84 - h.p 85| :=
      abs_sub_le (h.p 0) (h.p 84) (h.p 85)
    _ ≤ 84 * h.alpha4 + h.alpha88 := add_le_add hp h.joint

structure MLWEResourceProfile where
  q4 : ℕ
  q88 : ℕ
  alpha4 : ℝ
  alpha88 : ℝ
  alpha4_nonneg : 0 ≤ alpha4
  alpha88_nonneg : 0 ≤ alpha88

def MLWEResourceProfile.hybrid (r : MLWEResourceProfile) (p : ℕ → ℝ)
    (single : ∀ i < 84, |p i - p (i+1)| ≤ r.alpha4)
    (joint : |p 84 - p 85| ≤ r.alpha88) : MLWEHybrid :=
  { p := p, alpha4 := r.alpha4, alpha88 := r.alpha88,
    alpha4_nonneg := r.alpha4_nonneg, alpha88_nonneg := r.alpha88_nonneg,
    single := single, joint := joint }

theorem MLWEResourceProfile.hybrid_gap (r : MLWEResourceProfile) (p : ℕ → ℝ)
    (single : ∀ i < 84, |p i - p (i+1)| ≤ r.alpha4)
    (joint : |p 84 - p 85| ≤ r.alpha88) :
    |p 0 - p 85| ≤ 84 * r.alpha4 + r.alpha88 :=
  (r.hybrid p single joint).gap

/-- An explicit interface for the remaining cryptographic obligations.
Use a common ambient space by padding the purified executions. -/
structure Reduction (E : Type) [NormedAddCommGroup E] (q : Budget)
    (a b win : ℝ) where
  separated : ℝ
  good : ℝ
  simulated : ℝ
  owWire : ℝ
  ideal : ℕ → ℝ
  owNonneg : 0 ≤ owWire
  reject : Hop E q.j mu win separated
  realGood : GoodCoins E q.realG separated good
  simGood : GoodCoins E q.simG simulated good
  challenge : Hop E q.rows owWire simulated (1 / 2)
  seeds : Seeds E q.privateCalls owWire (ideal 0)
  columns : ∀ i < 84, |ideal i - ideal (i+1)| ≤ a
  joint : |ideal 84 - ideal 85| ≤ b
  terminal : Terminal (ideal 85)

def mu512 : ℝ := (1 / 2^256)^2

/-- Pure-public profile with a 512-bit private rejection seed. The seed is a
field of the decapsulation key, not a sender-side pre-shared secret. -/
structure PublicReduction512 (E : Type) [NormedAddCommGroup E] (q : Budget)
    (a b win : ℝ) where
  separated : ℝ
  good : ℝ
  simulated : ℝ
  owWire : ℝ
  ideal : ℕ → ℝ
  owNonneg : 0 ≤ owWire
  reject : Hop E q.j mu512 win separated
  realGood : GoodCoins E q.realG separated good
  simGood : GoodCoins E q.simG simulated good
  challenge : Hop E q.rows owWire simulated (1 / 2)
  seeds : Seeds E q.privateCalls owWire (ideal 0)
  columns : ∀ i < 84, |ideal i - ideal (i+1)| ≤ a
  joint : |ideal 84 - ideal 85| ≤ b
  terminal : Terminal (ideal 85)

def seedAmplitude (q : Budget) : ℝ := 2 * (q.privateCalls : ℝ) * √mu

def bound (q : Budget) (a b : ℝ) : ℝ :=
  2 * (q.j : ℝ) * √mu +
  2 * ((q.realG : ℝ) + q.simG) * √correctness +
  2 * (q.rows : ℝ) * (√(mu + 84 * a + b) + seedAmplitude q)

def bound512 (q : Budget) (a b : ℝ) : ℝ :=
  2 * (q.j : ℝ) * √mu512 +
  2 * ((q.realG : ℝ) + q.simG) * √correctness +
  2 * (q.rows : ℝ) * (√(mu + 84 * a + b) + seedAmplitude q)

theorem conditional_ind_cca_512 {E : Type} [NormedAddCommGroup E]
    {q : Budget} {a b win : ℝ} (t : PublicReduction512 E q a b win) :
    |win - 1 / 2| ≤ bound512 q a b := by
  have hm : 0 ≤ mu512 := by unfold mu512; positivity
  have hd : 0 ≤ correctness := by unfold correctness; positivity
  have endOW := direct_ow t.ideal a b t.columns t.joint t.terminal.upper
  have ow : √t.owWire ≤ √(mu + 84 * a + b) + seedAmplitude q :=
    (t.seeds.toHop.amplitude (by unfold mu; positivity)).trans
      (add_le_add (Real.sqrt_le_sqrt endOW) le_rfl)
  have target := (t.challenge.probability t.owNonneg).trans
    (mul_le_mul_of_nonneg_left ow (by positivity))
  have hj := abs_le.mp (t.reject.probability hm)
  have h1 := abs_le.mp (t.realGood.toHop.probability hd)
  have h2 := abs_le.mp (t.simGood.toHop.probability hd)
  have ht := abs_le.mp target
  unfold bound512
  apply abs_le.mpr
  constructor <;> linarith only [hj.1, hj.2, h1.1, h1.2, h2.1, h2.2, ht.1, ht.2]

def futurePublicQ : ℕ := 10001 * 2^12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem public_margin_10k {E : Type} [NormedAddCommGroup E]
    {q : Budget} {a b win : ℝ} (t : PublicReduction512 E q a b win)
    (hg : q.g ≤ futurePublicQ) (hh : q.h ≤ futurePublicQ)
    (hj : q.j ≤ futurePublicQ) (hd : q.d ≤ futurePublicQ)
    (hrs : q.rs ≤ futurePublicQ) (hx : q.x ≤ futurePublicQ)
    (hgap : 84 * a + b ≤ 99 / 2^256) :
    |win - 1 / 2| < 1 / 2^65 := by
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (t.columns 0 (by decide))
  have hb0 : 0 ≤ b := (abs_nonneg _).trans t.joint
  have hbound := conditional_ind_cca_512 t
  have hq : (futurePublicQ : ℝ) = 10001 * 2^12 := by
    unfold futurePublicQ
    norm_num
  have hg' : (q.g : ℝ) ≤ futurePublicQ := by exact_mod_cast hg
  have hh' : (q.h : ℝ) ≤ futurePublicQ := by exact_mod_cast hh
  have hj' : (q.j : ℝ) ≤ futurePublicQ := by exact_mod_cast hj
  have hd' : (q.d : ℝ) ≤ futurePublicQ := by exact_mod_cast hd
  have hrs' : (q.rs : ℝ) ≤ futurePublicQ := by exact_mod_cast hrs
  have hx' : (q.x : ℝ) ≤ futurePublicQ := by exact_mod_cast hx
  have hreal : (q.realG : ℝ) ≤ 2 * futurePublicQ + 1 := by
    unfold Budget.realG
    norm_num
    linarith
  have hsim : (q.simG : ℝ) ≤ 3 * futurePublicQ + 1 := by
    unfold Budget.simG
    norm_num
    linarith
  have hrows : (q.rows : ℝ) ≤ 2 * futurePublicQ := by
    unfold Budget.rows
    norm_num
    linarith
  have hprivate : (q.privateCalls : ℝ) ≤ 186 * futurePublicQ := by
    unfold Budget.privateCalls
    norm_num
    linarith
  have hmu : √mu = 1 / 2^128 := by
    rw [show mu = (1 / 2^128)^2 by unfold mu; norm_num]
    exact Real.sqrt_sq (by positivity)
  have hmu512 : √mu512 = 1 / 2^256 := by
    unfold mu512
    exact Real.sqrt_sq (by positivity)
  have hcorrect : √correctness = 1 / 2^171 := by
    have heq : correctness = (1 / 2^171)^2 := by
      unfold correctness
      rw [show (2 : ℝ)^342 = 2^171 * 2^171 by rw [← pow_add]]
      field_simp
    rw [heq]
    exact Real.sqrt_sq (by positivity)
  have hroot : √(mu + 84 * a + b) ≤ 10 / 2^128 := by
    have hmu0 : 0 ≤ mu := by unfold mu; positivity
    have harg : 0 ≤ mu + 84 * a + b := by nlinarith
    have hs := Real.sq_sqrt harg
    have hs0 := Real.sqrt_nonneg (mu + 84 * a + b)
    have hup : mu + 84 * a + b ≤ (10 / 2^128)^2 := by
      unfold mu
      nlinarith
    nlinarith
  have hfinal : bound512 q a b < 1 / 2^65 := by
    unfold bound512 seedAmplitude
    rw [hmu, hmu512, hcorrect]
    have hqj : 2 * (q.j : ℝ) * (1 / 2^256) ≤
        2 * futurePublicQ * (1 / 2^256) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj' (by norm_num)) (by positivity)
    have hsum : (q.realG : ℝ) + q.simG ≤
        (2 * futurePublicQ + 1) + (3 * futurePublicQ + 1) :=
      add_le_add hreal hsim
    have hcorr : 2 * ((q.realG : ℝ) + q.simG) * (1 / 2^171) ≤
        2 * ((2 * futurePublicQ + 1) + (3 * futurePublicQ + 1)) * (1 / 2^171) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) (by positivity)
    have hinner : √(mu + 84 * a + b) + 2 * (q.privateCalls : ℝ) * (1 / 2^128) ≤
        10 / 2^128 + 2 * (186 * futurePublicQ) * (1 / 2^128) :=
      add_le_add hroot
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprivate (by norm_num))
          (by positivity))
    have hrows' : 2 * (q.rows : ℝ) *
        (√(mu + 84 * a + b) + 2 * (q.privateCalls : ℝ) * (1 / 2^128)) ≤
        2 * (2 * futurePublicQ) *
        (10 / 2^128 + 2 * (186 * futurePublicQ) * (1 / 2^128)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrows (by norm_num)) hinner
        (by positivity) (by positivity)
    calc
      2 * (q.j : ℝ) * (1 / 2^256) +
          2 * ((q.realG : ℝ) + q.simG) * (1 / 2^171) +
          2 * (q.rows : ℝ) *
            (√(mu + 84 * a + b) + 2 * (q.privateCalls : ℝ) * (1 / 2^128))
          ≤ 2 * futurePublicQ * (1 / 2^256) +
            2 * ((2 * futurePublicQ + 1) + (3 * futurePublicQ + 1)) * (1 / 2^171) +
            2 * (2 * futurePublicQ) *
              (10 / 2^128 + 2 * (186 * futurePublicQ) * (1 / 2^128)) := by
        exact add_le_add (add_le_add hqj hcorr) hrows'
      _ < 1 / 2^65 := by rw [hq]; norm_num
  exact hbound.trans_lt hfinal

theorem pure_public_10k_64 {E : Type} [NormedAddCommGroup E]
    {q : Budget} {a b win : ℝ} (t : PublicReduction512 E q a b win)
    (hg : q.g ≤ futurePublicQ) (hh : q.h ≤ futurePublicQ)
    (hj : q.j ≤ futurePublicQ) (hd : q.d ≤ futurePublicQ)
    (hrs : q.rs ≤ futurePublicQ) (hx : q.x ≤ futurePublicQ)
    (ha : a ≤ 1 / 2^256) (hb : b ≤ 1 / 2^256) :
    |win - 1 / 2| < 1 / 2^64 := by
  have hgap : 84 * a + b ≤ 99 / 2^256 := by linarith only [ha, hb]
  exact (public_margin_10k t hg hh hj hd hrs hx hgap).trans (by norm_num)

/-! ### Executable outer-wrapper semantics and resource adaptation

The following model is the exact byte-level-independent shell shared by the
Python and native wrappers.  The PKE core is supplied as a relation.  This
separates the semantic obligations of the wrapper from the MLWE and BCH
proofs, while keeping the acceptance and rejection branches fully explicit.
-/

structure PKEModel (EK SK M R C K Z : Type) [DecidableEq C] where
  enc : EK → M → R → C
  dec : SK → C → M
  coins : EK → M → R
  valid : M → C → K
  reject : Z → C → K

def v5Encaps {EK SK M R C K Z : Type} [DecidableEq C]
    (p : PKEModel EK SK M R C K Z) (ek : EK) (m : M) : C × K :=
  (p.enc ek m (p.coins ek m), p.valid m (p.enc ek m (p.coins ek m)))

def v5Decaps {EK SK M R C K Z : Type} [DecidableEq C]
    (p : PKEModel EK SK M R C K Z) (ek : EK) (sk : SK) (z : Z) (c : C) : K :=
  let m := p.dec sk c
  if p.enc ek m (p.coins ek m) = c then p.valid m c else p.reject z c

theorem v5_honest_roundtrip {EK SK M R C K Z : Type} [DecidableEq C]
    (p : PKEModel EK SK M R C K Z) (ek : EK) (sk : SK) (z : Z) (m : M)
    (ok : p.dec sk (p.enc ek m (p.coins ek m)) = m) :
    v5Decaps p ek sk z (v5Encaps p ek m).1 = (v5Encaps p ek m).2 := by
  simp [v5Encaps, v5Decaps, ok]

theorem v5_failure_subset {EK SK M R C K Z : Type} [DecidableEq C]
    (p : PKEModel EK SK M R C K Z) (ek : EK) (sk : SK) (z : Z) (m : M)
    (bad : v5Decaps p ek sk z (v5Encaps p ek m).1 ≠ (v5Encaps p ek m).2) :
    p.dec sk (p.enc ek m (p.coins ek m)) ≠ m :=
  fun h => bad (v5_honest_roundtrip p ek sk z m h)

theorem v5_reject_branch {EK SK M R C K Z : Type} [DecidableEq C]
    (p : PKEModel EK SK M R C K Z) (ek : EK) (sk : SK) (z : Z) (c : C)
    (h : p.enc ek (p.dec sk c) (p.coins ek (p.dec sk c)) ≠ c) :
    v5Decaps p ek sk z c = p.reject z c := by
  simp [v5Decaps, h]

def v5RejectSeedBytes : ℕ := 64
def v5CompactSeedBytes : ℕ := 96
def v5CiphertextBytes : ℕ := 1576
def v5SharedKeyBytes : ℕ := 32

theorem v5_contract_lengths :
    v5RejectSeedBytes = 64 ∧ v5CompactSeedBytes = 96 ∧
      v5CiphertextBytes = 1576 ∧ v5SharedKeyBytes = 32 := by
  norm_num [v5RejectSeedBytes, v5CompactSeedBytes, v5CiphertextBytes, v5SharedKeyBytes]

structure ResourceSchedule where
  width : ℕ
  depth : ℕ
  classical : ℕ
  decaps : ℕ

def ResourceSchedule.capacity (s : ResourceSchedule) : ℕ :=
  s.classical + s.width * s.depth

def ResourceSchedule.toBudget (s : ResourceSchedule) : Budget :=
  { g := s.capacity, h := s.capacity, j := s.capacity, d := s.decaps,
    rs := s.capacity, x := s.capacity }

theorem resource_adaptive_v5 {E : Type} [NormedAddCommGroup E]
    (s : ResourceSchedule) {a b win : ℝ}
    (t : PublicReduction512 E s.toBudget a b win) :
    |win - 1 / 2| ≤ bound512 s.toBudget a b :=
  conditional_ind_cca_512 t

theorem ResourceSchedule.capacity_le_10k
    (s : ResourceSchedule) (hw : s.width ≤ 10000)
    (hd : s.depth ≤ 2^12) (hc : s.classical ≤ 2^12) :
    s.capacity ≤ futurePublicQ := by
  have hmul : s.width * s.depth ≤ 10000 * 2^12 :=
    Nat.mul_le_mul hw hd
  unfold ResourceSchedule.capacity futurePublicQ
  omega

theorem resource_pure_public_10k_64 {E : Type} [NormedAddCommGroup E]
    (s : ResourceSchedule) {a b win : ℝ}
    (t : PublicReduction512 E s.toBudget a b win)
    (hw : s.width ≤ 10000) (hd : s.depth ≤ 2^12)
    (hc : s.classical ≤ 2^12) (hp : s.decaps ≤ 2^12)
    (ha : a ≤ 1 / 2^256) (hb : b ≤ 1 / 2^256) :
    |win - 1 / 2| < 1 / 2^64 := by
  have hcap := s.capacity_le_10k hw hd hc
  refine pure_public_10k_64 t hcap hcap hcap ?_ hcap hcap ha hb
  exact hp.trans (by
    have : (2^12 : ℕ) ≤ futurePublicQ := by unfold futurePublicQ; norm_num
    exact this)

/-- In particular, the seed term is outside the OW square root. -/
theorem conditional_ind_cca {E : Type} [NormedAddCommGroup E]
    {q : Budget} {a b win : ℝ} (t : Reduction E q a b win) :
    |win - 1 / 2| ≤ bound q a b := by
  have hm : 0 ≤ mu := by unfold mu; positivity
  have hd : 0 ≤ correctness := by unfold correctness; positivity
  have endOW := direct_ow t.ideal a b t.columns t.joint t.terminal.upper
  have ow : √t.owWire ≤ √(mu + 84 * a + b) + seedAmplitude q :=
    (t.seeds.toHop.amplitude hm).trans (add_le_add (Real.sqrt_le_sqrt endOW) le_rfl)
  have target := (t.challenge.probability t.owNonneg).trans
    (mul_le_mul_of_nonneg_left ow (by positivity))
  have hj := abs_le.mp (t.reject.probability hm)
  have h1 := abs_le.mp (t.realGood.toHop.probability hd)
  have h2 := abs_le.mp (t.simGood.toHop.probability hd)
  have ht := abs_le.mp target
  unfold bound
  apply abs_le.mpr
  constructor <;> linarith only [hj.1, hj.2, h1.1, h1.2, h2.1, h2.2, ht.1, ht.2]

/-- Every correct message that hits an early decapsulation list is in
the image of that list under the deterministic decoder. -/
theorem early_count {M C : Type} [Fintype M] [DecidableEq M] [DecidableEq C]
    (g : M → C) (dec : C → M) (xs : Finset C) :
    (univ.filter fun m => g m ∈ xs).card ≤
      xs.card + (univ.filter fun m => dec (g m) ≠ m).card := by
  have sub : (univ.filter fun m => g m ∈ xs) ⊆
      (xs.image dec) ∪ (univ.filter fun m => dec (g m) ≠ m) := by
    intro m hm
    by_cases ok : dec (g m) = m
    · exact mem_union_left _ (mem_image.mpr ⟨g m, (mem_filter.mp hm).2, ok⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ok⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))

/-- Couple the adaptive game and a simulator which withholds the challenge
until requested. The views agree until an early query repeats that ciphertext.
Weights are over pre-challenge histories including keys and random tables. -/
structure Early (calls : ℕ) (adaptive first : ℝ) where
  Ω : Type
  M : Type
  C : Type
  [fo : Fintype Ω]
  [fm : Fintype M]
  [dm : DecidableEq M]
  [dc : DecidableEq C]
  size : Fintype.card M = 2^256
  g : Ω → M → C
  dec : Ω → C → M
  xs : Ω → Finset C
  limit : ∀ k, (xs k).card ≤ calls
  w : Ω → ℝ
  pos : ∀ k, 0 ≤ w k
  total : ∑ k, w k = 1
  fail : (∑ k, w k * ((univ.filter fun m => dec k (g k m) ≠ m).card : ℝ)) /
    (Fintype.card M : ℝ) ≤ certificate
  couple : |adaptive - first| ≤
    (∑ k, w k * ((univ.filter fun m => g k m ∈ xs k).card : ℝ)) / (Fintype.card M : ℝ)

def earlyLoss (calls : ℕ) : ℝ := (calls : ℝ) * mu + correctness

theorem Early.loss {n : ℕ} {p r : ℝ} (t : Early n p r) :
    |p - r| ≤ earlyLoss n := by
  letI := t.fo
  letI := t.fm
  letI := t.dm
  letI := t.dc
  have each (k : t.Ω) : t.w k * ((univ.filter fun m => t.g k m ∈ t.xs k).card : ℝ) ≤
      t.w k * ((n : ℝ) + ((univ.filter fun m => t.dec k (t.g k m) ≠ m).card : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (t.pos k)
    have h := (early_count (t.g k) (t.dec k) (t.xs k)).trans
      (Nat.add_le_add_right (t.limit k) _)
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr h
  have h := t.couple.trans (div_le_div_of_nonneg_right
    (sum_le_sum (s := univ) (fun k _ => each k)) (by positivity))
  simp_rw [mul_add] at h
  rw [sum_add_distrib, ← sum_mul, t.total, one_mul, add_div] at h
  refine h.trans (add_le_add ?_ (t.fail.trans certificate_rounding.le))
  rw [t.size, Nat.cast_pow, Nat.cast_ofNat]
  unfold mu
  rw [← mul_div_assoc, mul_one]

theorem adaptive_ind_cca_512 {E : Type} [NormedAddCommGroup E]
    {q : Budget} {n : ℕ} {a b p r : ℝ}
    (t : PublicReduction512 E q a b r) (e : Early n p r) :
    |p - 1 / 2| ≤ earlyLoss n + bound512 q a b := by
  rw [show p - 1 / 2 = (p - r) + (r - 1 / 2) by ring]
  exact (abs_add_le _ _).trans (add_le_add e.loss (conditional_ind_cca_512 t))

/-- The pre-challenge calls are a subset of the total classical decapsulations.
The only numerical MLWE premise is a joint sufficient budget. -/
theorem public_adaptive_10k_64 {E : Type} [NormedAddCommGroup E]
    (s : ResourceSchedule) {n : ℕ} {a b p r : ℝ}
    (t : PublicReduction512 E s.toBudget a b r) (e : Early n p r)
    (hw : s.width ≤ 10000) (hd : s.depth ≤ 2^12) (hc : s.classical ≤ 2^12)
    (htotal : s.decaps ≤ 2^12) (hn : n ≤ s.decaps) (hgap : 84 * a + b ≤ 99 / 2^256) :
    |p - 1 / 2| < 1 / 2^64 := by
  have cap := s.capacity_le_10k hw hd hc
  have hq : s.toBudget.d ≤ futurePublicQ :=
    htotal.trans (by unfold futurePublicQ; norm_num)
  have margin := public_margin_10k t cap cap cap hq cap cap hgap
  have he : earlyLoss n < 1 / 2^65 := by
    have hn' : (n : ℝ) ≤ 2^12 := by exact_mod_cast hn.trans htotal
    unfold earlyLoss mu correctness
    exact (add_le_add (mul_le_mul_of_nonneg_right hn' (by positivity : (0 : ℝ) ≤ 1 / 2^256))
      (le_refl ((1 : ℝ) / 2^342))).trans_lt (by
        rw [show (2 : ℝ)^342 = 2^171 * 2^171 from pow_add _ 171 171]
        norm_num)
  rw [show p - 1 / 2 = (p - r) + (r - 1 / 2) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (e.loss.trans_lt he) margin).trans_eq
    (by norm_num))

theorem adaptive_ind_cca {E : Type} [NormedAddCommGroup E]
    {q : Budget} {n : ℕ} {a b p r : ℝ}
    (t : Reduction E q a b r) (e : Early n p r) :
    |p - 1 / 2| ≤ earlyLoss n + bound q a b := by
  rw [show p - 1 / 2 = (p - r) + (r - 1 / 2) by ring]
  exact (abs_add_le _ _).trans (add_le_add e.loss (conditional_ind_cca t))

/-- In the ideal secret-mask game the challenge column is fresh. For any
fixed other transcript, XOR with a fixed base key permutes uniform masks. -/
theorem mask_fair {K : Type} [Fintype K] [Nonempty K] (perm : K ≃ K) (predict : K → ℝ) :
    ((∑ k, predict (perm k)) + (∑ k, (1 - predict k))) /
      (2 * (Fintype.card K : ℝ)) = 1 / 2 := by
  rw [Equiv.sum_comp perm predict, sum_sub_distrib, add_sub_cancel,
      sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  ring

def secretMass : ℝ := (1 / 2^256 : ℝ)^2
def maskBound (calls : ℕ) : ℝ := 2 * (calls : ℝ) * mu

/-- In the reference execution the external oracle is independent of the
secret. After conditioning on the rest of the tables, the untouched mask at
the challenge is uniform. The predictor includes all remaining quantum work. -/
structure Mask (E : Type) [NormedAddCommGroup E] (q : ℕ) (p r : ℝ)
    extends Trajectory E q p r where
  S : Type
  K : Type
  Ω : Type
  [fs : Fintype S]
  [fk : Fintype K]
  [nk : Nonempty K]
  [fo : Fintype Ω]
  size : Fintype.card S = (2^256)^2
  address : ℕ → S → ℝ
  slots : ∀ i < q, ∑ s, address i s ≤ 1
  independent : ∀ i < q, ‖hit i‖ ^ 2 ≤ (∑ s, address i s) / (Fintype.card S : ℝ)
  weight : Ω → ℝ
  total : ∑ x, weight x = 1
  shift : Ω → K ≃ K
  predict : Ω → K → ℝ
  fresh : r = ∑ x, weight x *
    (((∑ k, predict x (shift x k)) + (∑ k, (1 - predict x k))) /
      (2 * (Fintype.card K : ℝ)))

theorem Mask.fair {E : Type} [NormedAddCommGroup E] {q : ℕ} {p r : ℝ}
    (t : Mask E q p r) : r = 1/2 := by
  letI := t.fk
  letI := t.nk
  letI := t.fo
  rw [t.fresh]
  simp_rw [mask_fair]
  rw [← sum_mul, t.total, one_mul]

def Mask.toHop {E : Type} [NormedAddCommGroup E] {q : ℕ} {p r : ℝ}
    (t : Mask E q p r) : Hop E q secretMass p r :=
  { t.toTrajectory with
    mass := by
      letI := t.fs
      have each (i : ℕ) (hi : i ∈ range q) : ‖t.hit i‖ ^ 2 ≤ secretMass := by
        have h := mem_range.mp hi
        have b := (t.independent i h).trans (blind_guess _ (t.slots i h))
        rw [t.size, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at b
        unfold secretMass
        rw [div_pow, one_pow]
        exact b
      simpa using sum_le_sum each }

/-- A second sufficient route, only when an independent, uniform, unrevealed
512-bit preshared key and a separate ideal mask oracle are available. -/
theorem secret_ind_cca {E : Type} [NormedAddCommGroup E] {q : ℕ} {p r : ℝ}
    (t : Mask E q p r) : |p - 1/2| ≤ maskBound q := by
  have h := t.toHop.probability (by unfold secretMass; positivity)
  rw [t.fair] at h
  unfold secretMass at h
  rw [Real.sqrt_sq (by positivity)] at h
  exact h

theorem secret_adaptive {E : Type} [NormedAddCommGroup E] {q n : ℕ} {p r u : ℝ}
    (t : Mask E q r u) (e : Early n p r) :
    |p - 1/2| ≤ earlyLoss n + maskBound q := by
  rw [show p - 1 / 2 = (p - r) + (r - 1 / 2) by ring]
  exact (abs_add_le _ _).trans (add_le_add e.loss (secret_ind_cca t))

/-- The public-key simulator wraps the base challenge under its own PSK.
The secret-mask route can have a different challenge-first simulator. -/
theorem both_routes {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {q : Budget} {s n : ℕ} {p r v u a b : ℝ}
    (base : Reduction E q a b r) (e : Early n p r)
    (secret : Mask F s v u) (e' : Early n p v) :
    |p - 1/2| ≤ min (earlyLoss n + bound q a b) (earlyLoss n + maskBound s) :=
  le_min (adaptive_ind_cca base e) (secret_adaptive secret e')

/-- A width and depth scenario. External classical mask calls are separate.
One parallel quantum invocation uses at least one disjoint live qubit. -/
structure Schedule (q : ℕ) where
  layers : ℕ
  classical : ℕ
  active : ℕ → ℕ
  depth : layers ≤ 2^96
  classicalLimit : classical ≤ 2^96
  width : ∀ i < layers, active i ≤ 10000
  count : q ≤ classical + ∑ i ∈ range layers, active i

theorem Schedule.upper {q : ℕ} (s : Schedule q) : q ≤ 10001 * 2^96 := by
  have a := sum_le_sum (s := range s.layers) (fun i hi => s.width i (mem_range.mp hi))
  rw [sum_const, card_range, smul_eq_mul] at a
  have h := s.count.trans (Nat.add_le_add s.classicalLimit
    (a.trans (Nat.mul_le_mul_right 10000 s.depth)))
  exact h.trans (by norm_num)

theorem ten_thousand {E : Type} [NormedAddCommGroup E] {q n : ℕ} {p r u : ℝ}
    (t : Mask E q r u) (e : Early n p r)
    (s : Schedule q) (pre : n ≤ 2^96) :
    |p - 1/2| < 1 / 2^145 := by
  refine (secret_adaptive t e).trans_lt ?_
  have hq : (q : ℝ) ≤ 10001 * 2^96 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr s.upper
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have hn : (n : ℝ) ≤ 2^96 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr pre
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  unfold earlyLoss maskBound mu correctness
  have step := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hn (show (0 : ℝ) ≤ 1 / 2^256 by positivity))
      (le_refl ((1 : ℝ) / 2^342)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 2 by norm_num))
      (show (0 : ℝ) ≤ 1 / 2^256 by positivity))
  refine step.trans_lt ?_
  rw [show (2 : ℝ)^342 = 2^86 * 2^256 from pow_add _ 86 256,
      show (2 : ℝ)^256 = 2^111 * 2^145 from pow_add _ 111 145]
  field_simp
  norm_num

#print axioms VCB.relabel_bijective
#print axioms VCB.dec_swap
#print axioms VCB.public_swap
#print axioms VCB.challenge_column
#print axioms VCB.outside_row
#print axioms VCB.oracle_agreement
#print axioms VCB.tagged_seed_mass
#print axioms VCB.Seeds.toHop
#print axioms VCB.blind_guess
#print axioms VCB.masked_guess
#print axioms VCB.Terminal.upper
#print axioms VCB.marked_mass
#print axioms VCB.certificate_rounding
#print axioms VCB.GoodCoins.toHop
#print axioms VCB.direct_ow
#print axioms VCB.MLWEHybrid.gap
#print axioms VCB.MLWEResourceProfile.hybrid_gap
#print axioms VCB.Hop.distance
#print axioms VCB.Hop.amplitude
#print axioms VCB.Hop.probability
#print axioms VCB.conditional_ind_cca
#print axioms VCB.conditional_ind_cca_512
#print axioms VCB.public_margin_10k
#print axioms VCB.pure_public_10k_64
#print axioms VCB.v5_honest_roundtrip
#print axioms VCB.v5_failure_subset
#print axioms VCB.v5_reject_branch
#print axioms VCB.v5_contract_lengths
#print axioms VCB.resource_adaptive_v5
#print axioms VCB.ResourceSchedule.capacity_le_10k
#print axioms VCB.resource_pure_public_10k_64
#print axioms VCB.early_count
#print axioms VCB.Early.loss
#print axioms VCB.adaptive_ind_cca_512
#print axioms VCB.public_adaptive_10k_64
#print axioms VCB.adaptive_ind_cca
#print axioms VCB.mask_fair
#print axioms VCB.Mask.fair
#print axioms VCB.Mask.toHop
#print axioms VCB.secret_ind_cca
#print axioms VCB.secret_adaptive
#print axioms VCB.both_routes
#print axioms VCB.Schedule.upper
#print axioms VCB.ten_thousand
end VCB
