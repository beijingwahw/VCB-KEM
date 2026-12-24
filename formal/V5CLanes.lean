import V5Keccak
import Mathlib.Tactic.FinCases

/-! One uint64_t store per instruction. Numeric state and scratch addresses
are checked before translation. Scratch is arbitrary on entry to each phase. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace VCB.Keccak.C
abbrev Addr := Fin 25
abbrev Col := Fin 5
abbrev Shift := {n : ℕ // 0 < n ∧ n < 64}

structure Reg where
  state : Addr → Lane
  columns : Col → Lane
  temporary : Lane
  current : Lane

def atLane (s : State) (i : Addr) := s (Fin.ofNat 5 (i.val/5)) (Fin.ofNat 5 i.val)
def slot (y x : Col) : Addr := ⟨5*y.val + x.val,by omega⟩
def view (r : Reg) : State := fun y x => r.state (slot y x)
def start (s : State) : Reg := ⟨atLane s,fun _ => 0,0,0⟩

theorem address (i : Addr) :
    slot (Fin.ofNat 5 (i.val/5)) (Fin.ofNat 5 i.val) = i := by
  revert i; decide

theorem start_view (s : State) : view (start s) = s := by
  funext y x
  have idx : ∀ i j : Col, Fin.ofNat 5 ((slot i j).val/5) = i ∧
      Fin.ofNat 5 (slot i j).val = j := by decide
  simp only [view,start,atLane,(idx y x).1,(idx y x).2]

def turn (v : Lane) (s : Shift) := (v <<< s.val) ||| (v >>> (64 - s.val))

theorem safe_turn (s : Shift) :
    0 < s.val ∧ s.val < 64 ∧ 0 < 64 - s.val ∧ 64 - s.val < 64 := by
  have := s.property
  omega

theorem turn_eq (v : Lane) (s : Shift) : turn v s = v.rotateLeft s.val := by
  rw [BitVec.rotateLeft_eq_rotateLeftAux_of_lt s.property.2]
  rfl

inductive Op where
  | parityTo (k : Col) (a b c d e : Addr)
  | delta (a b : Col) (s : Shift)
  | xorLane (i : Addr)
  | loadT (i : Addr)
  | loadC (i : Addr)
  | writeRot (i : Addr) (s : Shift)
  | advance
  | copy (k : Col) (i : Addr)
  | mix (i : Addr) (a b c : Col)
  | constant (i : Addr)

def put {n : ℕ} (m : Fin n → Lane) (i : Fin n) (v : Lane) : Fin n → Lane :=
  fun j => if j.val = i.val then v else m j

theorem put_eq {n : ℕ} (m : Fin n → Lane) (i j : Fin n) (v : Lane) :
    put m i v j = if i = j then v else m j := by
  by_cases h : i = j
  · subst j; simp [put]
  · simp [put,h,show j.val ≠ i.val from fun e => h (Fin.ext e.symm)]

def exec (rc : Lane) (r : Reg) : Op → Reg
  | .parityTo k a b c d e => {r with columns := put r.columns k (r.state a ^^^ r.state b ^^^ r.state c ^^^ r.state d ^^^ r.state e)}
  | .delta a b s => {r with temporary := r.columns a ^^^ turn (r.columns b) s}
  | .xorLane i => {r with state := put r.state i (r.state i ^^^ r.temporary)}
  | .loadT i => {r with temporary := r.state i}
  | .loadC i => {r with current := r.state i}
  | .writeRot i s => {r with state := put r.state i (turn r.temporary s)}
  | .advance => {r with temporary := r.current}
  | .copy k i => {r with columns := put r.columns k (r.state i)}
  | .mix i a b c => {r with state := put r.state i (r.columns a ^^^ ((~~~(r.columns b)) &&& r.columns c))}
  | .constant i => {r with state := put r.state i (r.state i ^^^ rc)}

def run (rc : Lane) (r : Reg) (ops : List Op) : Reg := ops.foldl (exec rc) r

theorem split_run (c : Lane) (r : Reg) (ops : List Op) (n : ℕ) :
    run c (run c r (ops.take n)) (ops.drop n) = run c r ops := by
  unfold run
  rw [← List.foldl_append,List.take_append_drop]

def thetaOps : List Op := [
  .parityTo 0 0 5 10 15 20,
  .parityTo 1 1 6 11 16 21,
  .parityTo 2 2 7 12 17 22,
  .parityTo 3 3 8 13 18 23,
  .parityTo 4 4 9 14 19 24,
  .delta 4 1 ⟨1,by decide⟩,
  .xorLane 0,
  .xorLane 5,
  .xorLane 10,
  .xorLane 15,
  .xorLane 20,
  .delta 0 2 ⟨1,by decide⟩,
  .xorLane 1,
  .xorLane 6,
  .xorLane 11,
  .xorLane 16,
  .xorLane 21,
  .delta 1 3 ⟨1,by decide⟩,
  .xorLane 2,
  .xorLane 7,
  .xorLane 12,
  .xorLane 17,
  .xorLane 22,
  .delta 2 4 ⟨1,by decide⟩,
  .xorLane 3,
  .xorLane 8,
  .xorLane 13,
  .xorLane 18,
  .xorLane 23,
  .delta 3 0 ⟨1,by decide⟩,
  .xorLane 4,
  .xorLane 9,
  .xorLane 14,
  .xorLane 19,
  .xorLane 24]

def rhoOps : List Op := [
  .loadT 1,
  .loadC 10,
  .writeRot 10 ⟨1,by decide⟩,
  .advance,
  .loadC 7,
  .writeRot 7 ⟨3,by decide⟩,
  .advance,
  .loadC 11,
  .writeRot 11 ⟨6,by decide⟩,
  .advance,
  .loadC 17,
  .writeRot 17 ⟨10,by decide⟩,
  .advance,
  .loadC 18,
  .writeRot 18 ⟨15,by decide⟩,
  .advance,
  .loadC 3,
  .writeRot 3 ⟨21,by decide⟩,
  .advance,
  .loadC 5,
  .writeRot 5 ⟨28,by decide⟩,
  .advance,
  .loadC 16,
  .writeRot 16 ⟨36,by decide⟩,
  .advance,
  .loadC 8,
  .writeRot 8 ⟨45,by decide⟩,
  .advance,
  .loadC 21,
  .writeRot 21 ⟨55,by decide⟩,
  .advance,
  .loadC 24,
  .writeRot 24 ⟨2,by decide⟩,
  .advance,
  .loadC 4,
  .writeRot 4 ⟨14,by decide⟩,
  .advance,
  .loadC 15,
  .writeRot 15 ⟨27,by decide⟩,
  .advance,
  .loadC 23,
  .writeRot 23 ⟨41,by decide⟩,
  .advance,
  .loadC 19,
  .writeRot 19 ⟨56,by decide⟩,
  .advance,
  .loadC 13,
  .writeRot 13 ⟨8,by decide⟩,
  .advance,
  .loadC 12,
  .writeRot 12 ⟨25,by decide⟩,
  .advance,
  .loadC 2,
  .writeRot 2 ⟨43,by decide⟩,
  .advance,
  .loadC 20,
  .writeRot 20 ⟨62,by decide⟩,
  .advance,
  .loadC 14,
  .writeRot 14 ⟨18,by decide⟩,
  .advance,
  .loadC 22,
  .writeRot 22 ⟨39,by decide⟩,
  .advance,
  .loadC 9,
  .writeRot 9 ⟨61,by decide⟩,
  .advance,
  .loadC 6,
  .writeRot 6 ⟨20,by decide⟩,
  .advance,
  .loadC 1,
  .writeRot 1 ⟨44,by decide⟩,
  .advance]

def chiOps : List Op := [
  .copy 0 0,
  .copy 1 1,
  .copy 2 2,
  .copy 3 3,
  .copy 4 4,
  .mix 0 0 1 2,
  .mix 1 1 2 3,
  .mix 2 2 3 4,
  .mix 3 3 4 0,
  .mix 4 4 0 1,
  .copy 0 5,
  .copy 1 6,
  .copy 2 7,
  .copy 3 8,
  .copy 4 9,
  .mix 5 0 1 2,
  .mix 6 1 2 3,
  .mix 7 2 3 4,
  .mix 8 3 4 0,
  .mix 9 4 0 1,
  .copy 0 10,
  .copy 1 11,
  .copy 2 12,
  .copy 3 13,
  .copy 4 14,
  .mix 10 0 1 2,
  .mix 11 1 2 3,
  .mix 12 2 3 4,
  .mix 13 3 4 0,
  .mix 14 4 0 1,
  .copy 0 15,
  .copy 1 16,
  .copy 2 17,
  .copy 3 18,
  .copy 4 19,
  .mix 15 0 1 2,
  .mix 16 1 2 3,
  .mix 17 2 3 4,
  .mix 18 3 4 0,
  .mix 19 4 0 1,
  .copy 0 20,
  .copy 1 21,
  .copy 2 22,
  .copy 3 23,
  .copy 4 24,
  .mix 20 0 1 2,
  .mix 21 1 2 3,
  .mix 22 2 3 4,
  .mix 23 3 4 0,
  .mix 24 4 0 1]

def iotaOps : List Op := [
  .constant 0]

theorem theta_exec (c : Lane) (r : Reg) :
    view (run c r thetaOps) = theta (view r) := by
  funext y x
  rw [theta_at]
  fin_cases y <;> fin_cases x <;> rfl

theorem rho_exec (c : Lane) (r : Reg) :
    view (run c r rhoOps) = rhoPi (view r) := by
  funext y x
  fin_cases y <;> fin_cases x <;> try rfl
  change r.state 0 = (r.state 0).rotateLeft 0
  apply bits_ext
  intro i
  rw [rot_bit]
  exact congrArg (bit (r.state 0)) (sub_zero i).symm

theorem chi_exec (c : Lane) (r : Reg) :
    view (run c r chiOps) = chi (view r) := by
  funext y x
  fin_cases y <;> fin_cases x <;> rfl

theorem iota_exec (c : Lane) (r : Reg) :
    view (run c r iotaOps) = iota c (view r) := by
  funext y x
  by_cases h : y = 0 ∧ x = 0
  · obtain ⟨rfl,rfl⟩ := h
    rfl
  · have off : (slot y x).val ≠ (0 : Addr).val := by
      exact (show ∀ a b : Col, ¬(a = 0 ∧ b = 0) → (slot a b).val ≠ (0 : Addr).val by decide) y x h
    simp only [run,iotaOps,List.foldl_cons,List.foldl_nil,exec,view,put,
      if_neg off,iota,if_neg h]
    exact BitVec.xor_zero.symm

def code := thetaOps ++ rhoOps ++ chiOps ++ iotaOps
def cRound (r : Reg) (rc : Lane) := run rc r code

theorem instruction_count :
    (thetaOps.length, rhoOps.length, chiOps.length, iotaOps.length, code.length,
     constants.length * code.length) = (35,73,50,1,159,3816) := by decide

theorem cRound_eq (r : Reg) (rc : Lane) :
    view (cRound r rc) = round (view r) rc := by
  have seq (a b : List Op) : run rc r (a ++ b) = run rc (run rc r a) b :=
    List.foldl_append
  rw [cRound,code,seq,seq,seq,iota_exec,chi_exec,rho_exec,theta_exec]
  simp only [round,save_eq]

theorem resume_round (r : Reg) (rc : Lane) (n : ℕ) :
    view (run rc (run rc r (code.take n)) (code.drop n)) = round (view r) rc := by
  rw [split_run]
  exact cRound_eq r rc

theorem cRounds_eq (cs : List Lane) (r : Reg) :
    view (cs.foldl cRound r) = cs.foldl round (view r) := by
  induction cs generalizing r with
  | nil => rfl
  | cons c cs ih => rw [List.foldl_cons,List.foldl_cons,ih,cRound_eq]

def machine (s : State) := view (constants.foldl cRound (start s))

theorem machine_eq : machine = permute := by
  funext s
  simp only [machine,cRounds_eq,start_view,permute,steps_eq,grid_freeze]

theorem machine_returns (s : State) : ∃ k : ℕ, 0 < k ∧ machine^[k] s = s := by
  rw [machine_eq]
  exact returns _

end VCB.Keccak.C

#print axioms VCB.Keccak.C.address
#print axioms VCB.Keccak.C.start_view
#print axioms VCB.Keccak.C.safe_turn
#print axioms VCB.Keccak.C.turn_eq
#print axioms VCB.Keccak.C.put_eq
#print axioms VCB.Keccak.C.split_run
#print axioms VCB.Keccak.C.theta_exec
#print axioms VCB.Keccak.C.rho_exec
#print axioms VCB.Keccak.C.chi_exec
#print axioms VCB.Keccak.C.iota_exec
#print axioms VCB.Keccak.C.instruction_count
#print axioms VCB.Keccak.C.cRound_eq
#print axioms VCB.Keccak.C.resume_round
#print axioms VCB.Keccak.C.cRounds_eq
#print axioms VCB.Keccak.C.machine_eq
#print axioms VCB.Keccak.C.machine_returns
