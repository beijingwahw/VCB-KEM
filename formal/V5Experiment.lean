import V5Wire
import NTT
import V5Composition

/-! Shared v0.5 encryption and four executions of the challenge-first game.
A single stream supplies all concrete SHAKE calls. The SHA3 coin table r is
not a SHAKE call and remains an oracle in all four experiments. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5
open VCB.V5Wire Finset

scoped instance wireFinite : Fintype Wire :=
  Fintype.ofEquiv (Fin (2^12608)) ⟨fun x => ⟨x⟩,fun b => b.toFin,fun _ => rfl,fun _ => rfl⟩

abbrev Mat := Fin 4 → Vec
abbrev Bytes := List UInt8
abbrev Stream := Bytes → ℕ → Bytes
abbrev Public := Word × Mat × Columns

def bytes (n x : ℕ) : Bytes :=
  List.ofFn fun i : Fin n => UInt8.ofNat (x / 256^i.val)

def digest (x : Stream) (input : Bytes) : Word :=
  BitVec.ofNat 256 (((x input 32).take 32).foldr (fun b acc => b.toNat + 256 * acc) 0)

def sample (x : Stream) : Stream :=
  fun suffix => x (XOF.tag XOF.samplingDomain ++ suffix)

def poly (x : Stream) (seed : Word) (label : String) (i j : ℕ) : Poly :=
  let t := XOF.tag label
  let buf := sample x ([t.length.toUInt8] ++ t ++ bytes 32 seed.toNat ++ [i.toUInt8,j.toUInt8]) 64
  fun k =>
    let b := (buf[k.val / 4]?.getD 0).toNat / 4^(k.val % 4)
    ⟨(b % 2 + 3329 - (b/2) % 2) % 3329, Nat.mod_lt _ (by decide)⟩

def dot (u v : Vec) : Poly := ∑ i, NTT.negacyclic (u i) (v i)

theorem dot_buffers (u v : Vec) :
    (∑ i, NTT.buffered true (NTT.storedBase (NTT.buffered false (u i))
      (NTT.buffered false (v i)))) = dot u v := by
  unfold dot
  exact sum_congr rfl fun i _ => NTT.buffer_convolution _ _

def secrets (x : Stream) (sigma : Word) : Columns :=
  fun i j => poly x sigma "s" i.val j.val

def keyColumns (x : Stream) (sigma : Word) (a : Mat) : Columns :=
  fun i j => dot (a j) (secrets x sigma i) + poly x sigma "e" i.val j.val

def jointRows (x : Stream) (coins : Word) (a : Mat) (t : Columns) : Rows :=
  let r : Vec := fun i => poly x coins "r" 0 i.val
  (fun i => dot (fun j => a j i) r + poly x coins "e1" 0 i.val,
   fun i => dot (t i) r + poly x coins "e2" i.val 0)

structure System (K : Type) where
  seed : K → Word
  oracle : K → Stream
  fixed : Stream
  rho : Word → Word
  sigma : Word → Word
  matrix : Stream → Word → Mat
  levels : Word → Levels
  decrypt : Columns → Wire → Word

variable {K Z : Type}

def publicKey (b : System K) (k : K) (x : Stream) : Public :=
  let rho := b.rho (b.seed k)
  let a := b.matrix (sample x) rho
  (rho, a, keyColumns x (b.sigma (b.seed k)) a)

def encrypt (b : System K) (x : Stream) (pk : Public) : Encrypt Wire :=
  fun m c => serialize (jointRows x c pk.2.1 pk.2.2 + signal (b.levels m))

def enc (b : System K) (x : K → Stream) (k : K) :=
  encrypt b (x k) (publicKey b k (x k))

def dec (b : System K) (x : K → Stream) (k : K) :=
  b.decrypt (secrets (x k) (b.sigma (b.seed k)))

def kdf (x : Stream) (m : Word) (c : Wire) :=
  digest x (XOF.frame XOF.validDomain (bytes 32 m.toNat) (bytes 1576 c.toNat))

def reject (x : Stream) (z : Seed) (c : Wire) :=
  digest x (XOF.frame XOF.rejectDomain (bytes 64 z.val) (bytes 1576 c.toNat))

def setValid (x : Stream) (s : Draw Word Wire) : Draw Word Wire :=
  {s with t := fun c i => match i with
    | none => s.t c none
    | some m => kdf x m c}

def setReject (x : Stream) (s : Draw Word Wire) : Draw Word Wire :=
  {s with j := reject x}

theorem valid_step (x : Stream) (s : Draw Word Wire) (m : Word) (c : Wire) :
    publicOracle (setValid x s) (.inl (m, some c)) = kdf x m c ∧
    (setValid x s).j = s.j ∧ (setValid x s).r = s.r ∧
    actual (setValid x s) c none = s.j s.z c := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem reject_step (x : Stream) (s : Draw Word Wire) (z : Seed) (c : Wire) :
    publicOracle (setReject x s) (.inr (z,c)) = reject x z c ∧
    actual (setReject x s) c none = reject x s.z c ∧
    (setReject x s).r = s.r ∧ (setReject x s).t = s.t := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def program (e : Encrypt Wire) (d : Wire → Word) (s : Draw Word Wire) :
    Interface.Program Unit Unit where
  enc _ := e
  dec _ := d
  coins _ := s.r
  valid m c := actual s c (some m)
  reject _ c := actual s c none

theorem masked_view (e : Encrypt Wire) (d : Wire → Word) (s : Draw Word Wire) (c : Wire) :
    (observed e d s).2.2 c =
      if c = (observed e d s).1 then none else
        some (Interface.maskedDecaps (program e d s) () () (BitVec.ofNat 512 s.z.val) c) := by
  rw [Interface.masked_equation]
  rfl

variable [Fintype K] [Fintype Z]
abbrev Player (Z : Type) [Fintype Z] := Public → Adversary Word Wire Z

def play (b : System K) (a : Player Z) (q : ℕ)
    (x : K → Stream) (update : Draw Word Wire → Draw Word Wire) :=
  avg fun k => avg fun s => realWin (a (publicKey b k (x k))) (enc b x k) (dec b x k) q (update s)

def ideal (b : System K) (a : Player Z) (q : ℕ) := play b a q b.oracle id
def sampled (b : System K) (a : Player Z) (q : ℕ) := play b a q (fun _ => b.fixed) id
def valid (b : System K) (a : Player Z) (q : ℕ) := play b a q (fun _ => b.fixed) (setValid b.fixed)
def fixed (b : System K) (a : Player Z) (q : ℕ) :=
  play b a q (fun _ => b.fixed) (setReject b.fixed ∘ setValid b.fixed)

def player (b : System K) (a : Player Z) (k : K) := a (publicKey b k (b.oracle k))

theorem ideal_eq (b : System K) (a : Player Z) (q : ℕ) :
    ideal b a q = success (player b a) (enc b b.oracle) (dec b b.oracle) q := rfl

def xofCost (b : System K) (a : Player Z) (q : ℕ) :=
  XOF.stages (ideal b a q) (sampled b a q) (valid b a q) (fixed b a q)

theorem xof_games (b : System K) (a : Player Z) (q : ℕ) :
    |fixed b a q - ideal b a q| ≤ xofCost b a q := XOF.staged_distance _ _ _ _

end VCB.QGame.Joint.V5
end

#print axioms VCB.QGame.Joint.V5.dot_buffers
#print axioms VCB.QGame.Joint.V5.valid_step
#print axioms VCB.QGame.Joint.V5.reject_step
#print axioms VCB.QGame.Joint.V5.masked_view
#print axioms VCB.QGame.Joint.V5.ideal_eq
#print axioms VCB.QGame.Joint.V5.xof_games
