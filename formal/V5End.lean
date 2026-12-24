import V5Universal
import V5Seeded
import V5Replay

/-! Arbitrary successful matrix schedules. There is no fixed prefix
assumption in the game, and no supplied bound on the early transcript. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5
open VCB.V5Wire Finset

variable {Z : Type} [Fintype Z]

def adaptiveAPI (x : Stream) (h : Hash) (pk : Word → Public) (p : Policy Z) (pre q : ℕ) :=
  avg fun d : Word => avg fun s : Draw5 =>
    preWin p (pk d) (sealWire x (pk d)) (recover true (privateKey x h d))
      pre q (install x h (pk d) s)

theorem api_game (x : Stream) (h : Hash) (n : ℕ) (p : Policy Z) (pre q : ℕ) :
    adaptiveAPI x h (build x h n) p pre q = preGame (instance5 x h n) p pre q h := by
  unfold adaptiveAPI preGame
  have de : recover true = recover false := funext fun sk => funext (recover_eq sk)
  apply congrArg avg
  funext d
  simp only [build_fixed,private_eq,de,sealWire_eq (instance5 x h n) x _ rfl]
  simp only [enc, dec, instance5, scheme, id_eq]

theorem dynamic_bound {x : Stream} (hx : Coherent x) (h : Hash)
    (pk : Word → Public) (ok : ∀ d, ∃ r, generated x h d r = some (pk d))
    (p : Policy Z) (pre q : ℕ) :
    ∃ r, (∀ d, generated x h d r = some (pk d)) ∧
      |adaptiveAPI x h pk p pre q - 1/2| ≤ total5 x h (blockSize r) p pre q := by
  obtain ⟨r,hr⟩ := grow_total hx h fun d => (generated_exists hx h d).mp
    (let ⟨i,hi⟩ := ok d; ⟨i,pk d,hi⟩)
  have eq : pk = build x h (blockSize r) := by
    funext d
    obtain ⟨i,hi⟩ := ok d
    exact key_unique hi (hr d)
  rw [eq]
  refine ⟨r,hr,?_⟩
  rw [api_game]
  exact seeded_bound _ _ _ _ _ _

theorem productive_bound {x : Stream} (hx : Coherent x) (h : Hash)
    (hp : ∀ d, Productive (sample x) (derive h "rho" d)) (p : Policy Z) (pre q : ℕ) :
    ∃ pk : Word → Public, ∃ r,
      (∀ d, generated x h d r = some (pk d)) ∧
      |adaptiveAPI x h pk p pre q - 1/2| ≤ total5 x h (blockSize r) p pre q := by
  obtain ⟨r,hr⟩ := grow_total hx h hp
  exact ⟨_,dynamic_bound hx h _ (fun d => ⟨r,hr d⟩) p pre q⟩

def runMatrix (input output : _root_.System.FilePath) : IO Unit := do
  let rows := (← IO.FS.lines input).map parseBytes
  unless rows.size == 16 && rows.all (fun r => r.length == 3072) do throw (IO.userError "fixture")
  let x : Stream := fun label n =>
    (rows[4*(label[34]?.getD 0).toNat + (label[35]?.getD 0).toNat]!).take n
  unless (grow x 0 2).isSome do throw (IO.userError "incomplete")
  let data := matrixData (blockSize 2) x 0
  if (grow x 0 0).isSome || (grow x 0 1).isSome then throw (IO.userError "premature")
  let mut out := ByteArray.empty
  for i in List.finRange 4 do
    for j in List.finRange 4 do
      let values := scanC (x (matrixLabel 0 i j) 3072) 256
      unless values == (List.finRange 256).map (fun k => (((data.get i).get j).get k).val) do
        throw (IO.userError "matrix divergence")
      for v in values do
        out := (out.push v.toUInt8).push (v / 256).toUInt8
  IO.FS.writeBinFile output out

end VCB.QGame.Joint.V5
end

#print axioms VCB.QGame.Joint.V5.api_game
#print axioms VCB.QGame.Joint.V5.dynamic_bound
#print axioms VCB.QGame.Joint.V5.productive_bound
