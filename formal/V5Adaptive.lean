import V5Uniform

/-! Couple the adaptive prefix and the quantum phase on ONE planted draw.
Bad rows of that draw pay for both phases together. The fixed oracles
are replaced while the adaptive prefix is still present. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

open Finset

variable {Z : Type} [Fintype Z]

def prior (p : Policy Z) (pk : Public) (e : Encrypt Wire) (d : Wire → Word)
    (n : ℕ) (s : Draw5) : ℝ :=
  if s.m ∈ ((record (p.ask pk) (realReply e d s) n).2.image d) then 1 else 0

theorem prior_bound (p : Policy Z) (pk : Public) (e : Encrypt Wire) (d : Wire → Word)
    (n : ℕ) : avg (prior p pk e d n) ≤ n * mu := by
  rw [refresh V5.exchange (fun _ => rfl)]
  refine avg_bound fun s => ?_
  let xs := (record (p.ask pk) (realReply e d s) n).2.image d
  have le : xs.card ≤ n := card_image_le.trans (record_size ..)
  change avg (fun m => if m ∈ xs then (1:ℝ) else 0) ≤ _
  rw [avg,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h := (card_le_card (show (univ.filter fun m => m ∈ xs) ⊆ xs from
    fun _ hm => (mem_filter.mp hm).2)).trans le
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)).trans_eq ?_
  rw [word_count,Nat.cast_pow,Nat.cast_ofNat]
  unfold mu
  ring

theorem decoded (e : Encrypt Wire) (d : Wire → Word) (s : Draw5)
    (low : charge e d s < 1) (m : Word) : d (e m (s.r m)) = m := by
  by_contra ne
  have h : bad e d m (s.r m) ≤ charge e d s :=
    single_le_sum (f:=fun i => bad e d i (s.r i)) (by
      intro i _; dsimp only [bad]; split <;> norm_num) (mem_univ m)
  rw [bad,if_neg ne] at h
  exact (not_lt_of_ge h) low

theorem clean_coupled (e : Encrypt Wire) (d : Wire → Word) (s : Draw5)
    (low : charge e d (coupled e d s) < 1) : flagged e d s = narrow s := by
  funext x
  rcases x with ⟨m,_|c⟩|⟨z,c⟩
  · simp [flagged,narrow,fault]
  · by_cases h : m = s.m
    · subst m; simp [flagged,narrow,row]
    · have good := decoded e d _ low m
      rw [(shape e d s).2.2.1,planted,Function.update_of_ne h] at good
      have no : fault e d s (.inl (m,some c)) = false := by
        simp only [fault,decide_eq_false_iff_not]
        rintro ⟨_,rfl,ne⟩
        exact ne good
      simp [flagged,narrow,no]
  · rfl

theorem prefix_point (p : Policy Z) (pk : Public) (e : Encrypt Wire) (d : Wire → Word)
    (n q : ℕ) (s : Draw5) :
    let u := coupled e d s
    |preWin p pk e d n q u - refWin (delayed p n pk) e q s| ≤
      prior p pk e d n u + min 1 (charge e d u) +
      2 * √(q : ℝ) * √(loadAt (delayed p n pk) e q s (narrow s)) := by
  let u := coupled e d s
  have pos : 0 ≤ prior p pk e d n u := by unfold prior; split <;> norm_num
  by_cases low : charge e d u < 1
  · have h := one_draw (delayed p n pk) e d q s
    rw [clean_coupled e d s low] at h
    refine (abs_sub_le _ (realWin (delayed p n pk) e d q u) _).trans
      (add_le_add ((until_hit p pk e d n q u).trans ?_) h)
    refine le_trans (b:=prior p pk e d n u) ?_
      (le_add_of_nonneg_right (le_min (by norm_num) (charge_pos ..)))
    split
    · rename_i hit
      have mem := mem_image.mpr ⟨_, hit, decoded e d u low u.m⟩
      rw [prior,if_pos mem]
    · exact pos
  · have l := win_range (p.finish pk (record (p.ask pk) (realReply e d u) n).1) e d q u
    have r := interval (delayed p n pk) q (visible e s) (reference e s) s.bit
    refine le_trans (b:=1) ?_ ((le_add_of_nonneg_left pos).trans ?_)
    · dsimp only [preWin,refWin,u] at *
      exact abs_le.mpr ⟨by linarith only [l.1,r.2],by linarith only [l.2,r.1]⟩
    · rw [min_eq_left (le_of_not_gt low)]
      exact le_add_of_nonneg_right (by positivity)

def capped (e : Encrypt Wire) (d : Wire → Word) (s : Draw5) :=
  min 1 (charge e d s)

theorem prefix_additive (p : Policy Z) (pk : Public) (e : Encrypt Wire)
    (d : Wire → Word) (n q : ℕ) :
    |avg (preWin p pk e d n q) - 1/2| ≤
      n * mu + avg (capped e d) + 2 * q * √(guess (delayed p n pk) e q + mu512) := by
  let a := delayed p n pk
  rw [← joint_law e d (preWin p pk e d n q),← ref_fair a e q,← avg_sub]
  refine (avg_abs _).trans ((avg_mono (prefix_point p pk e d n q)).trans ?_)
  rw [avg_add,avg_add,joint_law e d (prior p pk e d n),joint_law e d (fun s => min 1 (charge e d s)),avg_scale]
  apply add_le_add (add_le_add (prior_bound ..) le_rfl)
  have root := (avg_le_root (fun s => loadAt a e q s (narrow s))
    (fun _ => cost_nonneg _ _ _)).trans (Real.sqrt_le_sqrt (narrow_mass a e q))
  refine (mul_le_mul_of_nonneg_left root (by positivity : 0 ≤ 2 * √(q : ℝ))).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg q),← mul_assoc,mul_assoc 2,
    Real.mul_self_sqrt (Nat.cast_nonneg q)]

def tableCost := avg (fun k => avg (capped (enc5 fixedHash k) (dec5 k)))

theorem table_cost_le : tableCost ≤ min 1 (2^256 * errorRate (enc5 fixedHash) dec5) := by
  apply le_min
  · exact avg_bound fun _ => avg_bound fun _ => min_le_left _ _
  · rw [← loss_rate]
    refine avg_mono fun k => ?_
    rw [← charge_avg]
    exact avg_mono fun _ => min_le_right _ _

def excess (a : Player Z) (q : ℕ) :=
  max 0 (stage fixedHash a q 0 - last5 fixedHash a q)

theorem excess_le (a : Player Z) (q : ℕ) : excess a q ≤ diffs fixedHash a q := by
  have t := transitions_bound (stage fixedHash a q) (last5 fixedHash a q)
  exact max_le ((abs_nonneg _).trans t) (abs_le.mp t).2

theorem mass_excess (a : Player Z) (q : ℕ) :
    measured (fun k => a (public5 fixedHash k)) (enc5 fixedHash) q ≤
      2 * (mu + excess a q) + rowLoss q := by
  have he : stage fixedHash a q 0 ≤ mu + excess a q :=
    (sub_le_iff_le_add'.mp (le_max_right _ _)).trans (add_le_add (last5_bound fixedHash a q) le_rfl)
  exact (mass_zero fixedHash a q).trans
    (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl)

def prefixWin (p : Policy Z) (n q : ℕ) (k : Ideal5) :=
  avg (preWin p (public5 fixedHash k) (enc5 fixedHash k) (dec5 k) n q)

def prefixIdeal (p : Policy Z) (n q : ℕ) :=
  selectLabels fixedHash (fun b => avg fun t => prefixWin p n q (b,t))

def idealBudget (p : Policy Z) (n q : ℕ) :=
  n * mu + tableCost +
    2 * q * √(2 * (mu + excess (delayed p n) q) + rowLoss q + mu512)

theorem ideal_pre_bound (p : Policy Z) (n q : ℕ) :
    |prefixIdeal p n q - 1/2| ≤ idealBudget p n q := by
  let a := fun k => delayed p n (public5 fixedHash k)
  let w := fun k => guess (a k) (enc5 fixedHash k) q + mu512
  have pos (k : Ideal5) : 0 ≤ w k := by
    unfold w guess
    rw [← extraction_law]
    exact add_nonneg (freq_nonneg ..) (by unfold mu512; positivity)
  have e : avg w = measured a (enc5 fixedHash) q + mu512 := by
    rw [avg_add,avg_const]; rfl
  have h := avg_mono (fun k => prefix_additive p (public5 fixedHash k)
    (enc5 fixedHash k) (dec5 k) n q)
  rw [avg_add,avg_add,avg_const,avg_scale] at h
  rw [idealBudget,prefixIdeal,label_law,avg_joint,← avg_const (Ω:=Ideal5) (1/2),← avg_sub]
  refine (avg_abs _).trans (h.trans ?_)
  have l := avg_le_root w pos
  rw [e] at l
  have hq : (0:ℝ) ≤ 2 * (q : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg q)
  have m := add_le_add (mass_excess (delayed p n) q) (le_refl mu512)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (l.trans (Real.sqrt_le_sqrt m)) hq)

def prefixPlay (p : Policy Z) (n q : ℕ) (update : Draw5 → Draw5) :=
  avg fun d : Word => avg fun s => preWin p (fixedKey d)
    (sealWire shake (fixedKey d)) (recover true (privateKey shake fixedHash d)) n q (update s)

theorem prefix_sampled (p : Policy Z) (n q : ℕ) :
    prefixPlay p n q id = avg (fun d =>
      prefixWin p n q (realize shake fixedHash (blockSize limit) d)) := by
  apply congrArg (avg (Ω:=Word))
  funext d
  have k := generated_prefix coherent_shake fixedHash d (key_limit d)
  rw [prefixWin,realized_key,(realized_program ..).1,(realized_program ..).2,k]
  rfl

def prefixStages (p : Policy Z) (n q : ℕ) :=
  XOF.stages (prefixIdeal p n q) (prefixPlay p n q id)
    (prefixPlay p n q (setValid shake))
    (prefixPlay p n q (setReject shake ∘ setValid shake))

def prefixCoins (p : Policy Z) (n q : ℕ) :=
  |adaptiveAPI shake fixedHash fixedKey p n q -
    prefixPlay p n q (setReject shake ∘ setValid shake)|

def jointGap (p : Policy Z) (n q : ℕ) :=
  |adaptiveAPI shake fixedHash fixedKey p n q - prefixIdeal p n q|

theorem joint_gap_le (p : Policy Z) (n q : ℕ) :
    jointGap p n q ≤ prefixCoins p n q + prefixStages p n q :=
  (abs_sub_le _ (prefixPlay p n q (setReject shake ∘ setValid shake)) _).trans
    (add_le_add le_rfl (XOF.staged_distance ..))

theorem adaptive_bound (p : Policy Z) (n q : ℕ) :
    |adaptiveAPI shake fixedHash fixedKey p n q - 1/2| ≤
      jointGap p n q + idealBudget p n q :=
  (abs_sub_le _ (prefixIdeal p n q) _).trans (add_le_add le_rfl (ideal_pre_bound ..))

theorem combined_bound (b : Buffers) (p : Policy Z) (n q : ℕ) :
    |adaptiveAPI (C.stream 31) cHash (cKey b) p n q - 1/2| ≤
      min (total5 shake fixedHash (blockSize limit) p n q)
        (jointGap p n q + idealBudget p n q) := by
  refine le_min (uniform_bound b p n q).2.2 ?_
  rw [xof_eq,cHash_eq,show cKey b = fixedKey from funext fun d => (keys_eq b d).1]
  exact adaptive_bound p n q

end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.prior_bound
#print axioms VCB.QGame.Joint.V5.Loop.decoded
#print axioms VCB.QGame.Joint.V5.Loop.clean_coupled
#print axioms VCB.QGame.Joint.V5.Loop.prefix_point
#print axioms VCB.QGame.Joint.V5.Loop.prefix_additive
#print axioms VCB.QGame.Joint.V5.Loop.table_cost_le
#print axioms VCB.QGame.Joint.V5.Loop.excess_le
#print axioms VCB.QGame.Joint.V5.Loop.mass_excess
#print axioms VCB.QGame.Joint.V5.Loop.ideal_pre_bound
#print axioms VCB.QGame.Joint.V5.Loop.prefix_sampled
#print axioms VCB.QGame.Joint.V5.Loop.joint_gap_le
#print axioms VCB.QGame.Joint.V5.Loop.adaptive_bound
#print axioms VCB.QGame.Joint.V5.Loop.combined_bound
