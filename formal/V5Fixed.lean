import V5Termination

/-! One concrete SHA3-256/SHAKE256 instantiation. Key generation uses
the first successful doubling round. No stream witnesses in the API. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5
open VCB.Keccak VCB.V5Wire
open Classical

theorem success (d : Word) :
    ∃ r, ∃ pk, generated shake fixedHash d r = some pk :=
  (generated_exists coherent_shake fixedHash d).mpr (all_seeds _)

def firstRound (d : Word) := Nat.find (success d)
def fixedKey (d : Word) := build shake fixedHash (blockSize (firstRound d)) d

theorem key_success (d : Word) :
    generated shake fixedHash d (firstRound d) = some (fixedKey d) := by
  obtain ⟨pk,h⟩ := Nat.find_spec (success d)
  exact h.trans (congrArg some (generated_prefix coherent_shake fixedHash d h))

theorem least_success (d : Word) (r : ℕ) (hr : r < firstRound d) :
    generated shake fixedHash d r = none := by
  cases h : generated shake fixedHash d r with
  | none => rfl
  | some pk => exact (Nat.find_min (success d) hr ⟨pk,h⟩).elim

theorem same_key (d : Word) {r : ℕ} {pk : Public}
    (ok : generated shake fixedHash d r = some pk) : pk = fixedKey d :=
  key_unique ok (key_success d)

def fixedProgram (d : Word) :=
  api shake fixedHash (fixedKey d) (privateKey shake fixedHash d)

theorem fixed_program (d : Word) :
    let k := realize shake fixedHash (blockSize (firstRound d)) d
    enc5 fixedHash k = sealWire shake (build shake fixedHash (blockSize (firstRound d)) d) ∧
    dec5 k = recover true (privateKey shake fixedHash d) :=
  realized_program shake fixedHash (blockSize (firstRound d)) d

theorem fixed_api (d : Word) (s : Draw Word Wire) :
    let p := fixedProgram d
    let out := v5Encaps (Interface.model p) () s.m
    let b := instance5 shake fixedHash (blockSize (firstRound d))
    observed (enc b (fun _ => shake) d) (dec b (fun _ => shake) d)
      (install shake fixedHash (fixedKey d) s) =
      (out.1, if s.bit then out.2 else s.fake, fun c => if c = out.1 then none
        else some (Interface.maskedDecaps p () () ⟨s.z⟩ c)) :=
  universal_api coherent_shake fixedHash d (key_success d) s

theorem fixed_bound {Z : Type} [Fintype Z] (p : Policy Z) (pre q : ℕ) :
    ∃ r, (∀ d, generated shake fixedHash d r = some (fixedKey d)) ∧
      |adaptiveAPI shake fixedHash fixedKey p pre q - 1/2| ≤
        total5 shake fixedHash (blockSize r) p pre q :=
  dynamic_bound coherent_shake fixedHash fixedKey (fun d => ⟨firstRound d,key_success d⟩) p pre q

end VCB.QGame.Joint.V5
end

#print axioms VCB.QGame.Joint.V5.success
#print axioms VCB.QGame.Joint.V5.key_success
#print axioms VCB.QGame.Joint.V5.least_success
#print axioms VCB.QGame.Joint.V5.same_key
#print axioms VCB.QGame.Joint.V5.fixed_program
#print axioms VCB.QGame.Joint.V5.fixed_api
#print axioms VCB.QGame.Joint.V5.fixed_bound
