import QROMMass

/-! One post-challenge IND-CCA experiment with a uniform challenge bit.
The strategy is a function of the permitted view, never of the hidden draw. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024
noncomputable section
namespace VCB.QGame.Joint
open Finset

variable {M C Z : Type} [Fintype M] [Fintype C] [Fintype Z]
  [DecidableEq M] [DecidableEq C]

def acceptProb (a : Adversary M C Z) (q : ℕ) (t : View C) (o : Address M C → Word) :=
  mass (project (a.yes t) (path a t o q))

def score (b : Bool) (p : ℝ) := if b then p else 1-p

def realWin (a : Adversary M C Z) (enc : M → Word → C) (dec : C → M)
    (q : ℕ) (s : Draw M C) :=
  score s.bit (acceptProb a q (observed enc dec s) (publicOracle s))

def refWin (a : Adversary M C Z) (enc : M → Word → C) (q : ℕ) (s : Draw M C) :=
  score s.bit (acceptProb a q (visible enc s) (reference enc s))

theorem ref_fair [Nonempty M] (a : Adversary M C Z) (enc : M → Word → C) (q : ℕ) :
    avg (refWin a enc q) = 1/2 := by
  apply fair _ toggle toggle_twice
  intro s
  have same : reference enc (toggle s) = reference enc s := by
    funext x
    rcases x with _|⟨z,c⟩ <;> rfl
  rw [refWin,refWin,same,show visible enc (toggle s) = visible enc s from rfl]
  change score (!s.bit) _ + score s.bit _ = _
  cases s.bit <;> simp [score]

theorem one_draw (a : Adversary M C Z) (enc : M → Word → C) (dec : C → M)
    (q : ℕ) (s : Draw M C) :
    |realWin a enc dec q (coupled enc dec s) - refWin a enc q s| ≤
      2 * √(q : ℝ) * √(loadAt a enc q s (flagged enc dec s)) := by
  let u := gate (Z:=Z) (publicOracle (coupled enc dec s))
  let v := gate (Z:=Z) (reference enc s)
  let p := fun x : Space M C Z => flagged enc dec s x.1
  have agree (i) : p (u i) = true ∧ p (v i) = true ∨ u i = v i := by
    cases h : flagged enc dec s i.1
    · right
      change access _ i = access _ i
      rw [access,access,oracle_eq _ _ _ _ h]
    · exact Or.inl ⟨h,h⟩
  have gap := game_bound u v p (a.yes (visible enc s)) agree
    _ (a.unit (visible enc s)) (a.next (visible enc s)) q
  have aux (b : Bool) (x y : ℝ) : |score b x - score b y| = |x-y| := by
    cases b
    · simp only [score,Bool.false_eq_true,if_false]
      rw [show 1-x-(1-y)=y-x by ring,abs_sub_comm]
    · rfl
  rw [realWin,refWin,(shape enc dec s).1,view_eq,aux]
  exact gap

def advantage (a : Adversary M C Z) (enc : M → Word → C) (dec : C → M) (q : ℕ) :=
  |avg (realWin a enc dec q) - 1/2|

theorem joint_gap [Nonempty M] (a : Adversary M C Z) (enc : M → Word → C)
    (dec : C → M) (q : ℕ) :
    advantage a enc dec q ≤ 2 * √(q : ℝ) * √(total a enc q (flagged enc dec)) := by
  rw [advantage,← joint_law enc dec,← ref_fair a enc q]
  exact avg_gap _ _ _ _ (by positivity) (fun s => cost_nonneg _ _ _) (one_draw a enc dec q)

def guess (a : Adversary M C Z) (enc : M → Word → C) (q : ℕ) :=
  avg (fun s => extract a enc q s s.m)

def failures (a : Adversary M C Z) (enc : M → Word → C) (dec : C → M) (q : ℕ) :=
  frequency a enc q (fault enc dec)

theorem marked_bound [Nonempty M] (a : Adversary M C Z) (enc : M → Word → C)
    (dec : C → M) (q : ℕ) :
    total a enc q (flagged enc dec) ≤
      q * (guess a enc q + failures a enc dec q + mu512) := by
  have h (s : Draw M C) : loadAt a enc q s (flagged enc dec s) ≤
      loadAt a enc q s (row s.m) + loadAt a enc q s (fault enc dec s) +
        loadAt a enc q s (privateRow s.z) := by
    let f := fun x : Space M C Z => row s.m x.1
    let g := fun x : Space M C Z => fault enc dec s x.1
    let j := fun x : Space M C Z => privateRow s.z x.1
    exact (union_cost (fun i => f i || g i) j (refPath a enc s) q).trans
      (add_le_add_right (union_cost f g (refPath a enc s) q) _)
  have h' := avg_mono h
  rw [avg_add,avg_add] at h'
  refine h'.trans ?_
  change total a enc q (fun s => row s.m) + total a enc q (fault enc dec) +
    total a enc q (fun s => privateRow s.z) ≤ _
  rw [total_eq a enc q (fun s => row s.m),total_eq a enc q (fault enc dec),
    extraction_law,mul_add,mul_add]
  exact add_le_add (le_refl _) (rejection_bound a enc q)

theorem ind_cca [Nonempty M] (a : Adversary M C Z) (enc : M → Word → C)
    (dec : C → M) (q : ℕ) :
    advantage a enc dec q ≤
      2 * q * √(guess a enc q + failures a enc dec q + mu512) := by
  refine (joint_gap a enc dec q).trans ?_
  have le := Real.sqrt_le_sqrt (marked_bound a enc dec q)
  refine (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 2 * √(q : ℝ))).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg q),← mul_assoc,mul_assoc 2,
    Real.mul_self_sqrt (Nat.cast_nonneg q)]

/-- Conditional composition. The sampling-to-ideal transition still requires
a seed-game witness, and the adjacent distributional gaps remain explicit. -/
theorem hybrid_bound [Nonempty M] {E : Type} [NormedAddCommGroup E]
    (a : Adversary M C Z) (enc : M → Word → C) (dec : C → M) (q privateCalls : ℕ)
    (h : MLWEHybrid) (seed : Seeds E privateCalls (guess a enc q) (h.p 0))
    (terminal : Terminal (h.p 85)) :
    advantage a enc dec q ≤ 2 * q * √(
      (√(mu + 84 * h.alpha4 + h.alpha88) + 2 * privateCalls * √mu)^2 +
      failures a enc dec q + mu512) := by
  have bound := (abs_le.mp h.gap).2
  have ub := terminal.upper
  have ow : h.p 0 ≤ mu + 84 * h.alpha4 + h.alpha88 := by linarith
  have amp := (seed.toHop.amplitude (by unfold mu; positivity)).trans
    (add_le_add (Real.sqrt_le_sqrt ow) le_rfl)
  have gg : 0 ≤ guess a enc q := by
    rw [guess,← extraction_law]
    exact freq_nonneg _ _ _ _
  have gg' := pow_le_pow_left₀ (Real.sqrt_nonneg _) amp 2
  rw [Real.sq_sqrt gg] at gg'
  exact (ind_cca a enc dec q).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add_right (add_le_add_right gg' _) _)) (by positivity))

end VCB.QGame.Joint
end

#print axioms VCB.QGame.Joint.ref_fair
#print axioms VCB.QGame.Joint.one_draw
#print axioms VCB.QGame.Joint.joint_gap
#print axioms VCB.QGame.Joint.marked_bound
#print axioms VCB.QGame.Joint.ind_cca
#print axioms VCB.QGame.Joint.hybrid_bound
