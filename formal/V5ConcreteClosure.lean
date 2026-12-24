import V5Adaptive

/-! Per-draw semantics of the two typed programs. The prefix uses the
unrestricted masked decoder. The challenge is excluded only in the
post-challenge view. No distance or hardness assumption is needed here. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire


variable {Z : Type} [Fintype Z]

def programOracle (a : Interface.Program Unit Unit) : Address Word Wire → Word
  | .inl (m,none) => a.coins () m
  | .inl (m,some c) => a.valid m c
  | .inr (z,c) => a.reject ⟨z⟩ c

def programView (a : Interface.Program Unit Unit) (s : Draw5) : View Wire :=
  let out := v5Encaps (Interface.model a) () s.m
  (out.1, if s.bit then out.2 else s.fake, fun c => if c = out.1 then none
    else some (Interface.maskedDecaps a () () ⟨s.z⟩ c))

def programWin (a : Interface.Program Unit Unit) (pk : Public)
    (p : Policy Z) (n q : ℕ) (s : Draw5) :=
  let replies := record (p.ask pk) (Interface.maskedDecaps a () () ⟨s.z⟩) n
  score s.bit (acceptProb (p.finish pk replies.1) q (programView a s) (programOracle a))

def wired (a : Interface.Program Unit Unit) (s : Draw5) : Draw5 :=
  {s with r := a.coins (), j := fun z => a.reject ⟨z⟩, t := fun c i => match i with
    | none => s.t c none
    | some m => a.valid m c}

theorem program_reply (a : Interface.Program Unit Unit) (s : Draw5) :
    Interface.maskedDecaps a () () ⟨s.z⟩ =
      realReply (a.enc ()) (a.dec ()) (wired a s) := by
  funext c
  rw [Interface.masked_equation]
  rfl

theorem program_view (a : Interface.Program Unit Unit) (s : Draw5) :
    programView a s = observed (a.enc ()) (a.dec ()) (wired a s) := by
  simp only [programView,Interface.masked_equation]
  rfl

theorem program_win (a : Interface.Program Unit Unit) (pk : Public)
    (p : Policy Z) (n q : ℕ) (s : Draw5) :
    programWin a pk p n q s =
      preWin p pk (a.enc ()) (a.dec ()) n q (wired a s) := by
  have eq : programOracle a = publicOracle (wired a s) := by
    funext i
    rcases i with ⟨m,_|c⟩|⟨z,c⟩ <;> rfl
  simp only [programWin,program_view,program_reply a s,eq]
  rfl

theorem wire_install (x : Stream) (h : Hash) (pk : Public) (sk : Columns) (s : Draw5) :
    wired (api x h pk sk) s = install x h pk s := by
  simp only [wired,api,install,setValid,setReject,Draw.mk.injEq,true_and,and_true]
  funext c i
  cases i <;> rfl

theorem program_install (x : Stream) (h : Hash) (pk : Public) (sk : Columns)
    (p : Policy Z) (n q : ℕ) (s : Draw5) :
    programWin (api x h pk sk) pk p n q s =
      preWin p pk (sealWire x pk) (recover true sk) n q (install x h pk s) := by
  have e : (api x h pk sk).enc () = sealWire x pk := by simp only [api]
  have d : (api x h pk sk).dec () = recover true sk := by simp only [api]
  rw [program_win,wire_install,e,d]

theorem concrete_functional_closure (b : Buffers) (d rho : Word)
    (p : Policy Z) (n q : ℕ) (s : Draw5) :
    cMatrix b rho = pyMatrix rho ∧
    generated shake fixedHash d limit = some (cKey b d) ∧
    cProgram b d = pyProgram d ∧
    programWin (cProgram b d) (cKey b d) p n q s =
      programWin (pyProgram d) (pyKey d) p n q s ∧
    programWin (pyProgram d) (pyKey d) p n q s =
      preWin p (fixedKey d) (sealWire shake (fixedKey d))
        (recover true (privateKey shake fixedHash d)) n q (install shake fixedHash (fixedKey d) s) := by
  rw [(keys_eq b d).1,(keys_eq b d).2,(programs_eq b d).1,(programs_eq b d).2]
  exact ⟨matrix_agree b rho,key_limit d,rfl,rfl,program_install ..⟩

def programGame (a : Word → Interface.Program Unit Unit) (pk : Word → Public)
    (p : Policy Z) (n q : ℕ) :=
  avg fun d => avg (programWin (a d) (pk d) p n q)

theorem program_game (x : Stream) (h : Hash) (pk : Word → Public)
    (p : Policy Z) (n q : ℕ) :
    programGame (fun d => api x h (pk d) (privateKey x h d)) pk p n q =
      adaptiveAPI x h pk p n q := by
  exact congrArg avg (funext fun d => congrArg avg (funext fun s => program_install ..))

theorem programs_bound (b : Buffers) (p : Policy Z) (n q : ℕ) :
    programGame (cProgram b) (cKey b) p n q = programGame pyProgram pyKey p n q ∧
    |programGame (cProgram b) (cKey b) p n q - 1/2| ≤
      min (total5 shake fixedHash (blockSize limit) p n q)
        (jointGap p n q + idealBudget p n q) := by
  unfold cProgram pyProgram
  rw [program_game,program_game]
  exact ⟨(uniform_bound b p n q).1,combined_bound b p n q⟩

end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.program_reply
#print axioms VCB.QGame.Joint.V5.Loop.program_view
#print axioms VCB.QGame.Joint.V5.Loop.program_win
#print axioms VCB.QGame.Joint.V5.Loop.wire_install
#print axioms VCB.QGame.Joint.V5.Loop.program_install
#print axioms VCB.QGame.Joint.V5.Loop.concrete_functional_closure
#print axioms VCB.QGame.Joint.V5.Loop.program_game
#print axioms VCB.QGame.Joint.V5.Loop.programs_bound
