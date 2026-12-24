import V5Dynamic
import V5History

/-! The common finite round is a proof device, not a runtime cutoff.
For a single key the result only needs productivity at that key. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5
open VCB.V5Wire Finset

open Classical

theorem sample_coherent {x : Stream} (hx : Coherent x) : Coherent (sample x) :=
  ⟨fun _ _ => hx.size _ _,fun _ _ _ le => hx.extend _ _ _ le⟩

theorem grow_later {x : Stream} {rho : Word} {i j : ℕ} {a : Mat}
    (ha : grow x rho i = some a) (le : i ≤ j) : grow x rho j = some a := by
  induction le with
  | refl => exact ha
  | step _ ih => rw [grow,ih]; rfl

theorem grow_unique {x : Stream} {rho : Word} {i j : ℕ} {a b : Mat}
    (ha : grow x rho i = some a) (hb : grow x rho j = some b) : a = b := by
  exact Option.some.inj ((grow_later ha (le_max_left i j)).symm.trans
    (grow_later hb (le_max_right i j)))

theorem common_round {x : Stream} (hx : Coherent x) (h : Hash)
    (hp : ∀ d, Productive (sample x) (derive h "rho" d)) :
    ∃ r, ∀ d, ∃ a, grow (sample x) (derive h "rho" d) r = some a := by
  have g := fun d => (grow_terminates (sample_coherent hx) _).mpr (hp d)
  choose k hk using g
  refine ⟨univ.sup k,fun d => ?_⟩
  obtain ⟨a,ha⟩ := hk d
  exact ⟨a,grow_later ha (le_sup (f:=k) (mem_univ d))⟩

def keyFor (x : Stream) (h : Hash) (d : Word) (a : Mat) : Public :=
  (derive h "rho" d,a,readTable (makeKeys x (derive h "sigma" d) a))

def generated (x : Stream) (h : Hash) (d : Word) (r : ℕ) : Option Public :=
  (grow (sample x) (derive h "rho" d) r).map (keyFor x h d)

theorem generated_prefix {x : Stream} (hx : Coherent x) (h : Hash) (d : Word)
    {r : ℕ} {pk : Public} (ok : generated x h d r = some pk) :
    pk = build x h (blockSize r) d := by
  unfold generated at ok
  rw [grow_eq (sample_coherent hx),checkedMatrix] at ok
  split at ok
  · exact (Option.some.inj ok).symm
  · contradiction

theorem key_unique {x : Stream} {h : Hash} {d : Word}
    {r t : ℕ} {pk pk' : Public} (ok : generated x h d r = some pk)
    (ok' : generated x h d t = some pk') : pk = pk' := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ok'
  rw [grow_unique ha hb]

theorem generated_exists {x : Stream} (hx : Coherent x) (h : Hash) (d : Word) :
    (∃ r pk, generated x h d r = some pk) ↔ Productive (sample x) (derive h "rho" d) := by
  rw [← grow_terminates (sample_coherent hx)]
  constructor
  · rintro ⟨r,pk,ok⟩
    obtain ⟨a,ha,_⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨r,a,ha⟩
  · rintro ⟨r,a,ha⟩
    exact ⟨r,_,Option.map_eq_some_iff.mpr ⟨a,ha,rfl⟩⟩

theorem universal_api {x : Stream} (hx : Coherent x) (h : Hash) (d : Word)
    {r : ℕ} {pk : Public} (ok : generated x h d r = some pk) (s : Draw Word Wire) :
    let b := scheme id (fun _ => x) x h (blockSize r)
    let p := api x h pk (privateKey x h d)
    let out := v5Encaps (Interface.model p) () s.m
    observed (enc b (fun _ => x) d) (dec b (fun _ => x) d) (install x h pk s) =
      (out.1, if s.bit then out.2 else s.fake, fun c => if c = out.1 then none
        else some (Interface.maskedDecaps p () () ⟨s.z⟩ c)) := by
  rw [generated_prefix hx h d ok]
  have e := api_view id (fun _ => x) x h (blockSize r) d s
  rw [build_eq id (fun _ => x) x h (blockSize r) d] at e
  have key : build x h (blockSize r) d = publicKey (scheme id (fun _ => x) x h (blockSize r)) d x :=
    build_eq id (fun _ => x) x h (blockSize r) d
  rw [key]
  exact e

theorem grow_total {x : Stream} (hx : Coherent x) (h : Hash)
    (hp : ∀ d, Productive (sample x) (derive h "rho" d)) :
    ∃ r, ∀ d, generated x h d r = some (build x h (blockSize r) d) := by
  obtain ⟨r,hr⟩ := common_round hx h hp
  refine ⟨r,fun d => ?_⟩
  obtain ⟨a,ha⟩ := hr d
  have ok : generated x h d r = some (keyFor x h d a) := Option.map_eq_some_iff.mpr ⟨a,ha,rfl⟩
  exact ok.trans (congrArg some (generated_prefix hx h d ok))

end VCB.QGame.Joint.V5
end

#print axioms VCB.QGame.Joint.V5.sample_coherent
#print axioms VCB.QGame.Joint.V5.grow_later
#print axioms VCB.QGame.Joint.V5.grow_unique
#print axioms VCB.QGame.Joint.V5.common_round
#print axioms VCB.QGame.Joint.V5.generated_prefix
#print axioms VCB.QGame.Joint.V5.key_unique
#print axioms VCB.QGame.Joint.V5.generated_exists
#print axioms VCB.QGame.Joint.V5.universal_api
#print axioms VCB.QGame.Joint.V5.grow_total
