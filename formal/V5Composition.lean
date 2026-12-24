import QROMFamily
import XOFContract
import PKEInterface

/-! Symbolic composition. Intermediate game probabilities are parameters.
Their differences are not claimed to be small. No numerical hardness,
fixed-function distance or timing observation is used as a premise. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024
noncomputable section

namespace VCB.Interface

def selectBits {n : ℕ} (accept : Bool) (valid reject : BitVec n) :=
  let mask := if accept then ~~~(0 : BitVec n) else 0
  (valid &&& mask) ||| (reject &&& ~~~mask)

theorem selectBits_correct {n : ℕ} (accept : Bool) (valid reject : BitVec n) :
    selectBits accept valid reject = if accept then valid else reject := by
  cases accept <;> simp [selectBits]

variable {EK SK : Type}

/-- Model the wrapper with both KDF calls and the bitwise selector. -/
def maskedDecaps (p : Program EK SK) (ek : EK) (sk : SK) (z : RejectSeed)
    (c : Ciphertext) : SharedKey :=
  let m := p.dec sk c
  let regenerated := p.enc ek m (p.coins ek m)
  selectBits (decide (regenerated = c)) (p.valid m c) (p.reject z c)

theorem masked_equation (p : Program EK SK) (ek : EK) (sk : SK) (z : RejectSeed)
    (c : Ciphertext) :
    maskedDecaps p ek sk z c = v5Decaps (model p) ek sk z c := by
  simp [maskedDecaps, selectBits_correct, v5Decaps, model]

def constructed (p : Program EK SK) (ek : EK) (sk : SK) (z : RejectSeed) : Wrapper p where
  ek := ek
  sk := sk
  z := z
  encaps := fun m =>
    let c := p.enc ek m (p.coins ek m)
    (c, p.valid m c)
  decaps := maskedDecaps p ek sk z
  encaps_eq := fun _ => rfl
  decaps_eq := masked_equation p ek sk z

theorem constructed_roundtrip (p : Program EK SK) (ek : EK) (sk : SK)
    (z : RejectSeed) (m : Message)
    (ok : p.dec sk (p.enc ek m (p.coins ek m)) = m) :
    maskedDecaps p ek sk z (p.enc ek m (p.coins ek m)) =
      p.valid m (p.enc ek m (p.coins ek m)) :=
  wrapper_roundtrip (constructed p ek sk z) m ok

end VCB.Interface

namespace VCB.XOF

def tag (domain : String) : List UInt8 :=
  domain.toList.map (fun c => c.toNat.toUInt8)

def samplingDomain := "VCB-KEM-1024/v0.4/X"

def frame (domain : String) (x c : List UInt8) :=
  tag domain ++ (x ++ c)

theorem framed_injective (d : String) {x x' c c' : List UInt8} {n : ℕ}
    (hx : x.length = n) (hx' : x'.length = n)
    (e : frame d x c = frame d x' c') : x = x' ∧ c = c' :=
  List.append_inj (List.append_cancel_left e) (hx.trans hx'.symm)

private theorem separate (d e : String) (hd : 19 ≤ (tag d).length)
    (he : 19 ≤ (tag e).length) (hne : (tag d).take 19 ≠ (tag e).take 19)
    (x y : List UInt8) : tag d ++ x ≠ tag e ++ y := by
  intro eq
  have t := congrArg (List.take 19) eq
  rw [List.take_append_of_le_length hd, List.take_append_of_le_length he] at t
  exact hne t

theorem domains_disjoint (x y s : List UInt8) :
    tag validDomain ++ x ≠ tag rejectDomain ++ y ∧
    tag validDomain ++ x ≠ tag samplingDomain ++ s ∧
    tag rejectDomain ++ y ≠ tag samplingDomain ++ s := by
  exact ⟨separate _ _ (by decide) (by decide) (by decide) _ _,
         separate _ _ (by decide) (by decide) (by decide) _ _,
         separate _ _ (by decide) (by decide) (by decide) _ _⟩

/-- The three terms are game changes, not per-call error rates. -/
def stages (ideal sampling valid fixed : ℝ) :=
  |sampling - ideal| + |valid - sampling| + |fixed - valid|

theorem staged_distance (ideal sampling valid fixed : ℝ) :
    |fixed - ideal| ≤ stages ideal sampling valid fixed := by
  unfold stages
  linarith only [abs_sub_le fixed valid ideal, abs_sub_le valid sampling ideal]

def stagedBridge (ideal sampling valid fixed : ℝ) : FixedBridge where
  ideal := ideal
  fixed := fixed
  epsilon := stages ideal sampling valid fixed
  distance := staged_distance _ _ _ _
  epsilon_nonneg := (abs_nonneg _).trans (staged_distance _ _ _ _)

theorem staged_ind_cca {ideal base : ℝ} (sampling valid fixed : ℝ)
    (h : |ideal - 1/2| ≤ base) :
    |fixed - 1/2| ≤ base + stages ideal sampling valid fixed :=
  fixed_bridge_bound (stagedBridge ideal sampling valid fixed) h

end VCB.XOF

namespace VCB.QGame.Joint
open Finset

/-- Allow a distinct charge for each column. The final term uses the actual
terminal expression directly, so there is no independent terminal scalar. -/
def transitions (p : ℕ → ℝ) (terminal : ℝ) :=
  (∑ i ∈ range 84, |p i - p (i+1)|) + |p 84 - terminal|

theorem chain (p : ℕ → ℝ) (n : ℕ) :
    |p 0 - p n| ≤ ∑ i ∈ range n, |p i - p (i+1)| := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ]
    exact (abs_sub_le (p 0) (p i) (p (i+1))).trans (add_le_add ih le_rfl)

theorem transitions_bound (p : ℕ → ℝ) (terminal : ℝ) :
    |p 0 - terminal| ≤ transitions p terminal :=
  (abs_sub_le (p 0) (p 84) terminal).trans (add_le_add (chain p 84) le_rfl)

theorem uniform_specialization (h : MLWEHybrid) :
    transitions h.p (h.p 85) ≤ 84 * h.alpha4 + h.alpha88 := by
  unfold transitions
  refine add_le_add ?_ h.joint
  calc
    _ ≤ ∑ _i ∈ range 84, h.alpha4 :=
      sum_le_sum fun i hi => h.single i (mem_range.mp hi)
    _ = _ := by simp

variable {K C Z W E : Type} [Fintype K] [Nonempty K] [Fintype C] [DecidableEq C]
  [Fintype Z] [Fintype W] [Nonempty W] [NormedAddCommGroup E]

/-- The fixed-game bound leaves all per-game differences visible. The
sampling, valid-key and rejection replacements refer to successive games.
The shared PKE, early coupling and seed interfaces are still obligations. -/
theorem adaptive_staged (a : K → Adversary Word C Z) (enc : K → Encrypt C)
    (dec : K → C → Word) (q calls pre : ℕ) (ideal sampling valid fixed : ℝ)
    (early : Early pre ideal (success a enc dec q))
    (p : ℕ → ℝ) (seeds : Seeds E calls (measured a enc q) (p 0))
    (view : W → K × Draw Word C) (shift : Word → W ≃ W) :
    |fixed - 1/2| ≤ earlyLoss pre + (2^256 * errorRate enc dec +
      2 * q * √((√(mu + transitions p (last a enc q view shift)) +
      2 * calls * √mu)^2 + mu512)) + XOF.stages ideal sampling valid fixed := by
  apply XOF.staged_ind_cca
  have ub : p 0 ≤ mu + transitions p (last a enc q view shift) := by
    linarith only [last_bound a enc q view shift,
      (abs_le.mp (transitions_bound p (last a enc q view shift))).2]
  have amp := (seeds.toHop.amplitude (by unfold mu; positivity)).trans
    (add_le_add (Real.sqrt_le_sqrt ub) le_rfl)
  have mg := pow_le_pow_left₀ (Real.sqrt_nonneg _) amp 2
  rw [Real.sq_sqrt (guess_pos a enc q)] at mg
  refine (abs_sub_le ideal (success a enc dec q) (1/2)).trans (add_le_add early.loss ?_)
  exact (family a enc dec q).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add_right mg _)) (by positivity)))

end VCB.QGame.Joint
end

#print axioms VCB.Interface.selectBits_correct
#print axioms VCB.Interface.masked_equation
#print axioms VCB.Interface.constructed_roundtrip
#print axioms VCB.XOF.framed_injective
#print axioms VCB.XOF.domains_disjoint
#print axioms VCB.XOF.staged_distance
#print axioms VCB.XOF.staged_ind_cca
#print axioms VCB.QGame.Joint.chain
#print axioms VCB.QGame.Joint.transitions_bound
#print axioms VCB.QGame.Joint.uniform_specialization
#print axioms VCB.QGame.Joint.adaptive_staged
