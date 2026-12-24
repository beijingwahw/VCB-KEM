import V5Slices
import V5RowFailure

/-! Install the independently decoded keys in the actual byte game.
All equalities hold before averaging, including adaptive queries. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

namespace Binary

noncomputable section

def decodedChallenge (native : Bool) (b : Buffers) : Bytes → Bytes → Option (Public × Wire × Word) :=
  if native then transmit (expand (C.stream 31) cHash (cKey b))
      (sendVia true (C.stream 31) cHash (cMatrix b)) (cMatrix b)
  else transmit (expand shake fixedHash pyKey) (sendVia false shake fixedHash pyMatrix) pyMatrix

def decodedReply (native : Bool) (b : Buffers) (raw : Bytes) (c : Wire) : Option Word := do
  let key ← if native then seedVia true (C.stream 31) cHash (cKey b) (cMatrix b) raw (wire.put c)
            else seedVia false shake fixedHash pyKey pyMatrix raw (wire.put c)
  exactRead msg key

theorem challenge_same (native : Bool) (b : Buffers) :
    decodedChallenge native b = challengeBytes b := by
  unfold decodedChallenge challengeBytes
  cases native
  · rw [if_neg (by decide : ¬ false = true),← (decoder_equivalence b).1,← (all_inputs b).1,
      ← show cMatrix b = pyMatrix from funext (matrix_agree b),send_via]
  · simp only [if_true,send_via]

theorem reply_same (native : Bool) (b : Buffers) :
    decodedReply native b = replyBytes b := by
  funext raw c
  simp only [decodedReply,replyBytes,← (decoder_equivalence b).2.2,ite_self,seed_via]

theorem decoded_total (native : Bool) (b : Buffers) (raw : Tape 96) (data : Tape 32) :
    (decodedChallenge native b raw.val data.val).isSome ∧
      ∀ c, (decodedReply native b raw.val c).isSome := by
  rw [challenge_same,reply_same]
  exact ⟨challenge_total b raw data,reply_total b raw⟩

variable {Z : Type} [Fintype Z]

def decodedPlay (native : Bool) (b : Buffers) (p : Policy Z) (n q : ℕ)
    (raw : Tape 96) (data : Tape 32) (s : Draw5) : ℝ :=
  let ok := decoded_total native b raw data
  let v := (decodedChallenge native b raw.val data.val).get ok.1
  let f := fun c => (decodedReply native b raw.val c).get (ok.2 c)
  let history := record (p.ask v.1) f n
  let view : View Wire := (v.2.1, if s.bit then v.2.2 else s.fake,
    fun c => if c = v.2.1 then none else some (f c))
  score s.bit (acceptProb (p.finish v.1 history.1) q view (oracle v.1))

theorem decoded_play (native : Bool) (b : Buffers) (p : Policy Z) (n q : ℕ) :
    decodedPlay native b p n q = play b p n q := by
  funext raw data s
  simp only [decodedPlay,play,challenge_same,reply_same]

attribute [local instance] tape96 tape32

def decodedGame (native : Bool) (b : Buffers) (p : Policy Z) (n q : ℕ) :=
  avg fun raw : Tape 96 => avg fun data : Tape 32 => avg (decodedPlay native b p n q raw data)

theorem decoded_game (native : Bool) (b : Buffers) (p : Policy Z) (n q : ℕ) :
    decodedGame native b p n q = byteGame b p n q := by
  unfold decodedGame byteGame
  rw [decoded_play]

theorem decoded_bound (native : Bool) (b : Buffers) (p : Policy Z) (n q : ℕ) :
    decodedGame native b p n q = programGame pyProgram pyKey p n q ∧
    |decodedGame native b p n q - 1/2| ≤ min (total5 shake fixedHash (blockSize limit) p n q)
      (jointGap p n q + (n * mu + avg (fun k => rowFailure (enc5 fixedHash k) (dec5 k)) +
        2 * q * √(2 * (mu + excess (delayed p n) q) + rowLoss q + mu512))) := by
  rw [decoded_game]
  have bound := byte_bound b p n q
  exact ⟨bound.1,le_min (bound.2.trans (min_le_left _ _)) (row_bound b p n q)⟩

open Finset

/-- The hypotheses refer to this strategy's actual query masses.  Neither
column bound is inferred from the size of the ring or the query budget. -/
theorem column_budget (a : Player Z) (q : ℕ) (u v : ℝ)
    (single : ∀ i : ℕ, i < 84 →
      |stage fixedHash a q i - stage fixedHash a q (i+1)| ≤ u)
    (last : |stage fixedHash a q 84 - last5 fixedHash a q| ≤ v) :
    excess a q ≤ 84*u + v := by
  refine (excess_le a q).trans ?_
  unfold diffs transitions
  refine add_le_add ?_ last
  calc
    _ ≤ ∑ _i ∈ range 84, u := sum_le_sum fun i hi => single i (mem_range.mp hi)
    _ = _ := by simp

/-- All four comparisons keep the same adaptive prefix, including SHA3 coins. -/
theorem prefix_budget (p : Policy Z) (n q : ℕ) (s k j c : ℝ)
    (sample : |prefixPlay p n q id - prefixIdeal p n q| ≤ s)
    (valid : |prefixPlay p n q (setValid shake) - prefixPlay p n q id| ≤ k)
    (reject : |prefixPlay p n q (setReject shake ∘ setValid shake) -
      prefixPlay p n q (setValid shake)| ≤ j)
    (coins : prefixCoins p n q ≤ c) :
    jointGap p n q ≤ c + (s + k + j) := by
  exact (joint_gap_le p n q).trans
    (add_le_add coins (add_le_add (add_le_add sample valid) reject))

/-- A sufficient numerical margin for the square-root term, including q = 0. -/
theorem query_budget (q : ℕ) (r : ℝ) (hq : q ≤ 2^26) (hr : r ≤ 99*mu) :
    2 * q * √(2 * (mu + r) + rowLoss q + mu512) ≤ 1 / 2^73 := by
  have h : (q : ℝ) ≤ 2^26 := by exact_mod_cast hq
  have hm : 0 ≤ mu := by unfold mu; positivity
  have hl : rowLoss q ≤ 8 * (2:ℝ)^26 * (2^26 * mu) := by
    unfold rowLoss
    gcongr
  have root : √(2 * (mu + r) + rowLoss q + mu512) ≤ 1 / 2^100 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hr) (by norm_num : (0:ℝ) ≤ 2)) hl) (le_refl mu512)).trans ?_
    norm_num [mu,mu512]
  calc
    _ ≤ 2 * (2:ℝ)^26 * (1 / 2^100) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) root
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by norm_num

/-- This is a conditional implication about the decoded program, not an
estimate of the concrete MLWE or hash gaps.  The charge for bad rows is
shared across the two phases. -/
theorem decoded_margin (native : Bool) (b : Buffers) (p : Policy Z) (n q : ℕ)
    (hn : n ≤ 2^12) (hq : q ≤ 2^26)
    (mass : excess (delayed p n) q ≤ 99 * mu)
    (hash : jointGap p n q ≤ 1 / 2^65)
    (failure : errorRate (enc5 fixedHash) dec5 ≤ 1 / 2^342) :
    |decodedGame native b p n q - 1/2| < 1 / 2^64 := by
  have tree := (decoded_bound native b p n q).2.trans (min_le_right _ _)
  rw [← table_exact] at tree
  have he := (table_cost_le.trans (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_left failure (by positivity : (0:ℝ) ≤ 2^256))
  have hn' : (n : ℝ) ≤ 2^12 := by exact_mod_cast hn
  have pre := mul_le_mul_of_nonneg_right hn' (by unfold mu; positivity : 0 ≤ mu)
  refine lt_of_le_of_lt (tree.trans (add_le_add hash
    (add_le_add (add_le_add pre he) (query_budget q _ hq mass)))) ?_
  norm_num [mu]

/-- One transparent allocation of the fixed-function budget. Every bound
on a game difference is an explicit hypothesis, not a new axiom. -/
theorem decoded_conditional64 (native : Bool) (b : Buffers) (p : Policy Z) (n q : ℕ)
    (hn : n ≤ 2^12) (hq : q ≤ 2^26)
    (single : ∀ i : ℕ, i < 84 →
      |stage fixedHash (delayed p n) q i - stage fixedHash (delayed p n) q (i+1)| ≤ mu)
    (last : |stage fixedHash (delayed p n) q 84 - last5 fixedHash (delayed p n) q| ≤ mu)
    (sample : |prefixPlay p n q id - prefixIdeal p n q| ≤ 1 / 2^67)
    (valid : |prefixPlay p n q (setValid shake) - prefixPlay p n q id| ≤ 1 / 2^67)
    (reject : |prefixPlay p n q (setReject shake ∘ setValid shake) -
      prefixPlay p n q (setValid shake)| ≤ 1 / 2^67)
    (coins : prefixCoins p n q ≤ 1 / 2^67)
    (failure : errorRate (enc5 fixedHash) dec5 ≤ 1 / 2^342) :
    |decodedGame native b p n q - 1/2| < 1 / 2^64 := by
  apply decoded_margin native b p n q hn hq _ _ failure
  · exact (column_budget _ _ _ _ single last).trans (by norm_num [mu])
  · exact (prefix_budget p n q _ _ _ _ sample valid reject coins).trans (by norm_num)

end

end Binary
end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.Binary.challenge_same
#print axioms VCB.QGame.Joint.V5.Loop.Binary.reply_same
#print axioms VCB.QGame.Joint.V5.Loop.Binary.decoded_total
#print axioms VCB.QGame.Joint.V5.Loop.Binary.decoded_play
#print axioms VCB.QGame.Joint.V5.Loop.Binary.decoded_game
#print axioms VCB.QGame.Joint.V5.Loop.Binary.decoded_bound
#print axioms VCB.QGame.Joint.V5.Loop.Binary.column_budget
#print axioms VCB.QGame.Joint.V5.Loop.Binary.prefix_budget
#print axioms VCB.QGame.Joint.V5.Loop.Binary.query_budget
#print axioms VCB.QGame.Joint.V5.Loop.Binary.decoded_margin
#print axioms VCB.QGame.Joint.V5.Loop.Binary.decoded_conditional64
