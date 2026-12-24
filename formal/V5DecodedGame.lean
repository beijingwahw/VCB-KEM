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
