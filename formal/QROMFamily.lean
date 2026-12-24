import QROMFailure

/-! Average over uniform key-generation tapes, not a per-key correctness
assumption. The terminal measurement is the reference query extractor. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024
noncomputable section
namespace VCB.QGame.Joint
open Finset

variable {K C Z : Type} [Fintype K] [Nonempty K] [Fintype C] [DecidableEq C] [Fintype Z]

theorem word_count : Fintype.card Word = 2^256 :=
  (Fintype.card_congr (show Fin (2^256) ≃ Word from
    ⟨fun x => ⟨x⟩,fun b => b.toFin,fun _ => rfl,fun _ => rfl⟩)).symm.trans (Fintype.card_fin _)

abbrev Encrypt (C : Type) := Word → Word → C

def success (a : K → Adversary Word C Z) (enc : K → Encrypt C)
    (dec : K → C → Word) (q : ℕ) := avg fun k => avg (realWin (a k) (enc k) (dec k) q)

def errorRate (enc : K → Encrypt C) (dec : K → C → Word) :=
  avg (fun k => avg (fun m => avg (bad (enc k) (dec k) m)))

def measured (a : K → Adversary Word C Z) (enc : K → Encrypt C) (q : ℕ) :=
  avg (fun k => guess (a k) (enc k) q)

omit [Nonempty K] [DecidableEq C] [Fintype C] in
theorem loss_rate (enc : K → Encrypt C) (dec : K → C → Word) :
    avg (fun k => loss (enc k) (dec k)) = 2^256 * errorRate enc dec := by
  rw [errorRate,← avg_scale]
  apply congrArg avg
  funext k
  rw [loss,avg,word_count,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]

omit [Nonempty K] in
theorem guess_pos (a : K → Adversary Word C Z) (enc : K → Encrypt C) (q : ℕ) :
    0 ≤ measured a enc q := by
  refine div_nonneg (sum_nonneg fun k _ => ?_) (by positivity)
  rw [guess,← extraction_law]
  exact freq_nonneg _ _ _ _

theorem family (a : K → Adversary Word C Z) (enc : K → Encrypt C)
    (dec : K → C → Word) (q : ℕ) :
    |success a enc dec q - 1/2| ≤
      2^256 * errorRate enc dec + 2 * q * √(measured a enc q + mu512) := by
  let w := fun k => guess (a k) (enc k) q + mu512
  have n (k : K) : 0 ≤ w k := by
    unfold w guess
    rw [← extraction_law]
    exact add_nonneg (freq_nonneg _ _ _ _) (by unfold mu512; positivity)
  have e : avg w = measured a enc q + mu512 := by
    rw [avg_add,avg_const]; rfl
  have h := avg_mono (fun k => additive (a k) (enc k) (dec k) q)
  rw [avg_add,loss_rate,avg_scale] at h
  rw [success,← avg_const (Ω:=K) (1/2),← avg_sub]
  refine (avg_abs _).trans (h.trans ?_)
  rw [← e]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (avg_le_root w n) (by positivity))

variable {W E : Type} [Fintype W] [Nonempty W] [NormedAddCommGroup E]

def last (a : K → Adversary Word C Z) (enc : K → Encrypt C) (q : ℕ)
    (view : W → K × Draw Word C) (shift : Word → W ≃ W) :=
  let out := fun w => extract (a (view w).1) (enc (view w).1) q (view w).2
  ((∑ m, ∑ w, out (shift m w) m) / (Fintype.card W : ℝ)) / (Fintype.card Word : ℝ)

omit [Nonempty K] [Fintype K] in
theorem last_bound (a : K → Adversary Word C Z) (enc : K → Encrypt C) (q : ℕ)
    (view : W → K × Draw Word C) (shift : Word → W ≃ W) :
    last a enc q view shift ≤ mu := by
  have h := masked_guess shift
    (fun w => extract (a (view w).1) (enc (view w).1) q (view w).2)
    (fun _ => extract_budget _ _ _ _)
  conv_rhs at h => rw [word_count,Nat.cast_pow,Nat.cast_ofNat]
  exact h

/-- The remaining transition interfaces are explicit. In particular an
arbitrary extractor distribution or a terminal mass inequality is not input. -/
theorem adaptive (a : K → Adversary Word C Z) (enc : K → Encrypt C)
    (dec : K → C → Word) (q calls pre : ℕ) (win : ℝ)
    (early : Early pre win (success a enc dec q))
    (h : MLWEHybrid) (seeds : Seeds E calls (measured a enc q) (h.p 0))
    (view : W → K × Draw Word C) (shift : Word → W ≃ W)
    (endLaw : h.p 85 = last a enc q view shift) :
    |win - 1/2| ≤ earlyLoss pre + (2^256 * errorRate enc dec +
      2 * q * √((√(mu + 84*h.alpha4 + h.alpha88) + 2 * calls * √mu)^2 + mu512)) := by
  have t := last_bound a enc q view shift
  have ub : h.p 0 ≤ mu + 84*h.alpha4 + h.alpha88 := by
    linarith only [t,endLaw,(abs_le.mp h.gap).2]
  have amp := (seeds.toHop.amplitude (by unfold mu; positivity)).trans
    (add_le_add (Real.sqrt_le_sqrt ub) le_rfl)
  have mg := pow_le_pow_left₀ (Real.sqrt_nonneg _) amp 2
  rw [Real.sq_sqrt (guess_pos a enc q)] at mg
  refine (abs_sub_le win (success a enc dec q) (1/2)).trans (add_le_add early.loss ?_)
  exact (family a enc dec q).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add_right mg _)) (by positivity)))

end VCB.QGame.Joint
end

#print axioms VCB.QGame.Joint.word_count
#print axioms VCB.QGame.Joint.loss_rate
#print axioms VCB.QGame.Joint.family
#print axioms VCB.QGame.Joint.last_bound
#print axioms VCB.QGame.Joint.adaptive
