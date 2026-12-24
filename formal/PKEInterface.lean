import VCB

/-! The typed boundary between the v0.5 wrapper and the abstract QROM game.

The record is intentionally explicit.  A concrete implementation has to
provide the five PKE operations and the two wrapper equations.  Once those
equations are supplied, the QROM game uses exactly the same encapsulation and
decapsulation functions.  This file proves the composition step and records
the byte-level sizes used by the Python wrapper.
-/
set_option autoImplicit false
namespace VCB.Interface

abbrev Message := BitVec 256
abbrev Coins := BitVec 256
abbrev Ciphertext := BitVec 12608
abbrev SharedKey := BitVec 256
abbrev RejectSeed := BitVec 512

def messageBytes : Nat := 32
def coinsBytes : Nat := 32
def ciphertextBytes : Nat := 1576
def sharedKeyBytes : Nat := 32
def rejectSeedBytes : Nat := 64

structure Program (EK SK : Type) where
  enc : EK → Message → Coins → Ciphertext
  dec : SK → Ciphertext → Message
  coins : EK → Message → Coins
  valid : Message → Ciphertext → SharedKey
  reject : RejectSeed → Ciphertext → SharedKey

def model {EK SK : Type} (p : Program EK SK) :
    PKEModel EK SK Message Coins Ciphertext SharedKey RejectSeed where
  enc := p.enc
  dec := p.dec
  coins := p.coins
  valid := p.valid
  reject := p.reject

structure Wrapper {EK SK : Type} (p : Program EK SK) where
  ek : EK
  sk : SK
  z : RejectSeed
  encaps : Message → Ciphertext × SharedKey
  decaps : Ciphertext → SharedKey
  encaps_eq : ∀ m, encaps m = v5Encaps (model p) ek m
  decaps_eq : ∀ c, decaps c = v5Decaps (model p) ek sk z c

theorem wrapper_encaps {EK SK : Type} {p : Program EK SK}
    (w : Wrapper p) (m : Message) :
    w.encaps m = v5Encaps (model p) w.ek m :=
  w.encaps_eq m

theorem wrapper_decaps {EK SK : Type} {p : Program EK SK}
    (w : Wrapper p) (c : Ciphertext) :
    w.decaps c = v5Decaps (model p) w.ek w.sk w.z c :=
  w.decaps_eq c

theorem wrapper_roundtrip {EK SK : Type} {p : Program EK SK}
    (w : Wrapper p) (m : Message)
    (ok : p.dec w.sk (p.enc w.ek m (p.coins w.ek m)) = m) :
    w.decaps (w.encaps m).1 = (w.encaps m).2 := by
  rw [w.decaps_eq, w.encaps_eq]
  exact v5_honest_roundtrip (model p) w.ek w.sk w.z m ok

theorem wrapper_failure_subset {EK SK : Type} {p : Program EK SK}
    (w : Wrapper p) (m : Message)
    (bad : w.decaps (w.encaps m).1 ≠ (w.encaps m).2) :
    p.dec w.sk (p.enc w.ek m (p.coins w.ek m)) ≠ m := by
  rw [w.decaps_eq, w.encaps_eq] at bad
  exact v5_failure_subset (model p) w.ek w.sk w.z m bad

theorem wrapper_reject {EK SK : Type} {p : Program EK SK}
    (w : Wrapper p) (c : Ciphertext)
    (bad : p.enc w.ek (p.dec w.sk c) (p.coins w.ek (p.dec w.sk c)) ≠ c) :
    w.decaps c = p.reject w.z c := by
  rw [w.decaps_eq]
  exact v5_reject_branch (model p) w.ek w.sk w.z c bad

theorem byte_contract :
    messageBytes = 32 ∧ coinsBytes = 32 ∧ ciphertextBytes = 1576 ∧
      sharedKeyBytes = 32 ∧ rejectSeedBytes = 64 := by
  norm_num [messageBytes, coinsBytes, ciphertextBytes, sharedKeyBytes, rejectSeedBytes]

end VCB.Interface

#print axioms VCB.Interface.wrapper_encaps
#print axioms VCB.Interface.wrapper_decaps
#print axioms VCB.Interface.wrapper_roundtrip
#print axioms VCB.Interface.wrapper_failure_subset
#print axioms VCB.Interface.wrapper_reject
#print axioms VCB.Interface.byte_contract
