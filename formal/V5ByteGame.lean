import V5ByteAPI

/-! The byte game starts with independent uniform 96-byte and 32-byte tapes.
Each reply in the prefix comes from the compact byte decoder. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

namespace Binary


abbrev Tape (n : ℕ) := {xs : Bytes // xs.length = n}

def inputSeed (k : Word × Seed) : Tape 96 :=
  ⟨seed.put (k.1,⟨k.2⟩), (seed.size _).trans field_widths.2.2.1⟩

def inputMsg (m : Word) : Tape 32 := ⟨msg.put m,(msg.size m).trans field_widths.1⟩

theorem full_octets {n : ℕ} (xs : Bytes) (e : xs.length = n) :
    ∃ v, (octets n).put v = xs := by
  refine ⟨BitVec.ofNat (8*n) (asNat xs),?_⟩
  exact ((exact_read ..).mp (by rw [octets_exact,if_pos e])).symm

theorem seed_bijection : Function.Bijective inputSeed := by
  constructor
  · rintro ⟨d,z⟩ ⟨d',z'⟩ eq
    have e : seed.put (d,⟨z⟩) = seed.put (d',⟨z'⟩) := congrArg Subtype.val eq
    have a := read_put seed (d,⟨z⟩)
    rw [e,read_put] at a
    obtain ⟨rfl,t⟩ := Prod.mk.inj (Option.some.inj a)
    exact Prod.ext rfl (congrArg BitVec.toFin t.symm)
  · rintro ⟨xs,len⟩
    obtain ⟨d,hd⟩ := full_octets (xs.take 32) (show (xs.take 32).length = 32 by simp [len])
    obtain ⟨z,hz⟩ := full_octets (xs.drop 32) (show (xs.drop 32).length = 64 by simp [len])
    refine ⟨(d,z.toFin),Subtype.ext ?_⟩
    change (octets 32).put d ++ (octets 64).put z = xs
    rw [hd,hz,List.take_append_drop]

theorem message_bijection : Function.Bijective inputMsg := by
  constructor
  · intro m n eq
    have e : msg.put m = msg.put n := congrArg Subtype.val eq
    exact (exact_read msg (msg.put m) n).mpr e |>.symm.trans (read_put msg m) |>
      Option.some.inj |>.symm
  · rintro ⟨xs,len⟩
    obtain ⟨m,hm⟩ := full_octets xs len
    exact ⟨m,Subtype.ext hm⟩

def seeds := Equiv.ofBijective inputSeed seed_bijection
def messages := Equiv.ofBijective inputMsg message_bijection
local instance tape96 : Fintype (Tape 96) := Fintype.ofEquiv _ seeds
local instance tape32 : Fintype (Tape 32) := Fintype.ofEquiv _ messages

def transmit (gen : Bytes → Option (Bytes × Bytes))
    (enc : Bytes → Bytes → Option (Bytes × Bytes)) (matrix : Matrix)
    (raw data : Bytes) : Option (Public × Wire × Word) := do
  let (ek,_) ← gen raw
  let (ct,key) ← enc ek data
  let t ← exactRead pub ek
  let c ← exactRead wire ct
  let k ← exactRead msg key
  return (rebuild matrix t,c,k)

theorem transmit_eq (gen : Bytes → Option (Bytes × Bytes))
    (enc : Bytes → Bytes → Option (Bytes × Bytes)) (matrix : Matrix)
    (raw data dk : Bytes) (pk : Public) (out : Wire × Word)
    (hg : gen raw = some (pub.put (dropMatrix pk),dk))
    (he : enc (pub.put (dropMatrix pk)) data = some (wire.put out.1,msg.put out.2))
    (hm : rebuild matrix (dropMatrix pk) = pk) :
    transmit gen enc matrix raw data = some (pk,out) := by
  simp only [transmit,hg,he,read_put,Option.bind_eq_bind,Option.bind_some,Option.pure_def,hm]

def challengeBytes (b : Buffers) :=
  transmit (expand (C.stream 31) cHash (cKey b)) (send (C.stream 31) cHash (cMatrix b)) (cMatrix b)

def replyBytes (b : Buffers) (raw : Bytes) (c : Wire) : Option Word := do
  let key ← fromSeed true (C.stream 31) cHash (cKey b) (cMatrix b) raw (wire.put c)
  exactRead msg key

theorem challenge_ok (b : Buffers) (d : Word) (z : Seed) (m : Word) :
    challengeBytes b (inputSeed (d,z)).val (inputMsg m).val =
      some (cKey b d, v5Encaps (Interface.model (cProgram b d)) () m) := by
  unfold challengeBytes
  exact transmit_eq _ _ _ _ _ _ _ _ (expand_eq (C.stream 31) cHash (cKey b) d ⟨z⟩)
    (send_api (C.stream 31) cHash (cMatrix b) (cKey b d)
      (privateKey (C.stream 31) cHash d) m (loaded_key b d)) (loaded_key b d)

theorem reply_ok (b : Buffers) (d : Word) (z : Seed) (c : Wire) :
    replyBytes b (inputSeed (d,z)).val c =
      some (Interface.maskedDecaps (cProgram b d) () () ⟨z⟩ c) := by
  simp only [replyBytes,inputSeed,compact_api,read_put,Option.bind_eq_bind,Option.bind_some]

theorem challenge_total (b : Buffers) (raw : Tape 96) (data : Tape 32) :
    (challengeBytes b raw.val data.val).isSome := by
  obtain ⟨⟨d,z⟩,rfl⟩ := seed_bijection.surjective raw
  obtain ⟨m,rfl⟩ := message_bijection.surjective data
  rw [challenge_ok]; rfl

theorem reply_total (b : Buffers) (raw : Tape 96) (c : Wire) :
    (replyBytes b raw.val c).isSome := by
  obtain ⟨⟨d,z⟩,rfl⟩ := seed_bijection.surjective raw
  rw [reply_ok]; rfl

def oracle (pk : Public) : Address Word Wire → Word
  | .inl (m,none) => coinsFor cHash (ekHash cHash (dropMatrix pk)) m
  | .inl (m,some c) => kdf (C.stream 31) m c
  | .inr (z,c) => reject (C.stream 31) z c

theorem oracle_eq (b : Buffers) (d : Word) :
    oracle (cKey b d) = programOracle (cProgram b d) := by
  funext i
  rcases i with ⟨m,_|c⟩|⟨z,c⟩
  · rw [oracle,hash_layout]; rfl
  · rfl
  · rfl

variable {Z : Type} [Fintype Z]

def play (b : Buffers) (p : Policy Z) (n q : ℕ) (raw : Tape 96) (data : Tape 32)
    (s : Draw5) : ℝ :=
  let v := (challengeBytes b raw.val data.val).get (challenge_total b raw data)
  let f := fun c => (replyBytes b raw.val c).get (reply_total b raw c)
  let history := record (p.ask v.1) f n
  let view : View Wire := (v.2.1, if s.bit then v.2.2 else s.fake,
    fun c => if c = v.2.1 then none else some (f c))
  score s.bit (acceptProb (p.finish v.1 history.1) q view (oracle v.1))

theorem get_success {A : Type} {x : Option A} {a : A} (h : x = some a) (ok : x.isSome) :
    x.get ok = a := by subst x; rfl

theorem play_eq (b : Buffers) (p : Policy Z) (n q : ℕ) (d : Word) (z : Seed) (m : Word)
    (s : Draw5) :
    play b p n q (inputSeed (d,z)) (inputMsg m) s =
      programWin (cProgram b d) (cKey b d) p n q {s with z := z, m := m} := by
  simp only [play,get_success (challenge_ok b d z m),get_success (reply_ok b d z _),
    oracle_eq,programWin,programView]

def byteGame (b : Buffers) (p : Policy Z) (n q : ℕ) :=
  avg fun raw : Tape 96 => avg fun data : Tape 32 => avg (play b p n q raw data)

theorem reindex {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    avg f = avg (fun a => f (e a)) := by
  rw [avg,avg,Equiv.sum_comp,Fintype.card_congr e]

theorem insert_tapes (f : Draw5 → ℝ) : avg f =
    avg (fun z : Seed => avg fun m : Word => avg fun s : Draw5 => f {s with z := z,m := m}) := by
  rw [refresh hidden hidden_twice,avg_comm]
  apply congrArg avg
  funext z
  rw [refresh V5.exchange (fun _ => rfl),avg_comm]
  rfl

theorem byte_game_eq (b : Buffers) (p : Policy Z) (n q : ℕ) :
    byteGame b p n q = programGame (cProgram b) (cKey b) p n q := by
  rw [byteGame,reindex seeds,split_mean,programGame]
  apply congrArg avg
  funext d
  rw [insert_tapes (programWin (cProgram b d) (cKey b d) p n q)]
  apply congrArg avg
  funext z
  rw [reindex messages]
  exact congrArg avg (funext fun m => congrArg avg (funext fun s => play_eq b p n q d z m s))

theorem byte_bound (b : Buffers) (p : Policy Z) (n q : ℕ) :
    byteGame b p n q = programGame pyProgram pyKey p n q ∧
    |byteGame b p n q - 1/2| ≤ min (total5 shake fixedHash (blockSize limit) p n q)
      (jointGap p n q + idealBudget p n q) := by
  rw [byte_game_eq]
  exact programs_bound b p n q

end Binary
end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.Binary.full_octets
#print axioms VCB.QGame.Joint.V5.Loop.Binary.seed_bijection
#print axioms VCB.QGame.Joint.V5.Loop.Binary.message_bijection
#print axioms VCB.QGame.Joint.V5.Loop.Binary.transmit_eq
#print axioms VCB.QGame.Joint.V5.Loop.Binary.challenge_ok
#print axioms VCB.QGame.Joint.V5.Loop.Binary.reply_ok
#print axioms VCB.QGame.Joint.V5.Loop.Binary.challenge_total
#print axioms VCB.QGame.Joint.V5.Loop.Binary.reply_total
#print axioms VCB.QGame.Joint.V5.Loop.Binary.oracle_eq
#print axioms VCB.QGame.Joint.V5.Loop.Binary.get_success
#print axioms VCB.QGame.Joint.V5.Loop.Binary.play_eq
#print axioms VCB.QGame.Joint.V5.Loop.Binary.reindex
#print axioms VCB.QGame.Joint.V5.Loop.Binary.insert_tapes
#print axioms VCB.QGame.Joint.V5.Loop.Binary.byte_game_eq
#print axioms VCB.QGame.Joint.V5.Loop.Binary.byte_bound
