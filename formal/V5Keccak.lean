import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/-! The executable 24-round permutation used in the fixed sponge. Prove
injectivity componentwise, without a permutation or random-oracle axiom. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
namespace VCB.Keccak

abbrev Lane := BitVec 64
abbrev State := Fin 5 → Fin 5 → Lane
abbrev Plane := Fin 5 → Fin 64 → Bool

def bit (v : Lane) (i : Fin 64) := v.getLsbD i.val

theorem bits_ext {v w : Lane} (h : ∀ i, bit v i = bit w i) : v = w :=
  BitVec.eq_of_getLsbD_eq fun i hi => h ⟨i,hi⟩

theorem rot_bit (w : Lane) (r : ℕ) (i : Fin 64) :
    bit (w.rotateLeft r) i = bit w (i - (⟨r % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64)) := by
  simp only [bit,BitVec.getLsbD_rotateLeft,Fin.sub_def,decide_eq_true i.isLt,
    Bool.true_and]
  by_cases h : i.val < r % 64
  · simp only [h,decide_true,Bool.cond_true]
    congr 1
    omega
  · simp only [h,decide_false,Bool.cond_false]
    congr 1
    omega

theorem rotate_injective (r : ℕ) : Function.Injective (fun w : Lane => w.rotateLeft r) := by
  intro v w e
  apply bits_ext
  intro i
  have t := congrArg (fun z => bit z (i + (⟨r % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64))) e
  simpa only [rot_bit,add_sub_cancel_right] using t

def xor5 (a b c d e : Lane) := a ^^^ b ^^^ c ^^^ d ^^^ e
def parity (s : State) (x : Fin 5) := xor5 (s 0 x) (s 1 x) (s 2 x) (s 3 x) (s 4 x)
def change (s : State) (x : Fin 5) :=
  parity s (x-1) ^^^ (parity s (x+1)).rotateLeft 1

def theta (s : State) : State :=
  let cache := Vector.ofFn (change s)
  fun y x => s y x ^^^ cache.get x

theorem theta_at (s : State) (y x : Fin 5) : theta s y x = s y x ^^^ change s x := by
  unfold theta
  rw [show (Vector.ofFn (change s)).get x = change s x from Vector.getElem_ofFn x.isLt]

theorem theta_parity (s : State) (x : Fin 5) :
    parity (theta s) x = parity s x ^^^ change s x := by
  apply bits_ext
  intro i
  simp only [parity,xor5,theta_at,bit,BitVec.getLsbD_xor]
  generalize (s 0 x).getLsbD i.val = a
  generalize (s 1 x).getLsbD i.val = b
  generalize (s 2 x).getLsbD i.val = c
  generalize (s 3 x).getLsbD i.val = d
  generalize (s 4 x).getLsbD i.val = e
  generalize (change s x).getLsbD i.val = f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

def relation (f : Plane) (a : Fin 5) (k : Fin 64) :=
  ∀ x i, f x i = (f (x-a) i ^^ f (x+a) (i-k))

theorem twice {f : Plane} {a : Fin 5} {k : Fin 64} (h : relation f a k) :
    relation f (a+a) (k+k) := by
  intro x i
  calc
    _ = _ := h x i
    _ = _ := by
      rw [h (x-a) i, h (x+a) (i-k), sub_add_cancel, add_sub_cancel_right,
        sub_sub,sub_sub,add_assoc]
      exact (show ∀ b c d : Bool, (b ^^ c ^^ (c ^^ d)) = (b ^^ d) by decide) _ _ _

theorem trivial_relation (f : Plane) (h : relation f 1 1) : ∀ x i, f x i = false := by
  have t : relation f 4 0 := twice (twice (twice (twice (twice (twice h)))))
  intro x i
  have a := t 0 i
  have b := t 1 i
  have c := t 2 i
  have d := t 3 i
  have e := t 4 i
  simp only [sub_zero] at a b c d e
  have test : ∀ u v w y z : Bool, u = (v ^^ z) → v = (w ^^ u) → w = (y ^^ v) →
      y = (z ^^ w) → z = (u ^^ y) → u = false ∧ v = false ∧ w = false ∧ y = false ∧ z = false := by decide
  obtain ⟨h0,h1,h2,h3,h4⟩ := test (f 0 i) (f 1 i) (f 2 i) (f 3 i) (f 4 i) a b c d e
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem theta_injective : Function.Injective theta := by
  intro s t e
  let f : Plane := fun x i => bit (parity s x) i ^^ bit (parity t x) i
  have rel : relation f 1 1 := by
    intro x i
    have q := congrArg (fun z => bit (parity z x) i) e
    have flip : ∀ a b c d e g : Bool, (a ^^ (b ^^ c)) = (d ^^ (e ^^ g)) →
        (a ^^ d) = (b ^^ e ^^ (c ^^ g)) := by decide
    have xor_bit (u v : Lane) : bit (u ^^^ v) i = (bit u i ^^ bit v i) := BitVec.getLsbD_xor
    simp only [theta_parity,change,xor_bit,rot_bit] at q
    exact flip _ _ _ _ _ _ q
  have hp : parity s = parity t := by
    funext x
    apply bits_ext
    intro i
    exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ (trivial_relation f rel x i)
  funext y x
  have eq := congrFun (congrFun e y) x
  rw [theta_at,theta_at,change,change,hp] at eq
  exact (BitVec.xor_left_inj _).mp eq

def offsets : Array ℕ := #[
  0,1,62,28,27, 36,44,6,55,20, 3,10,43,25,39, 41,45,15,21,8, 18,2,61,56,14]

def rhoPi (s : State) : State := fun y x =>
  let u := x + 3*y
  (s x u).rotateLeft offsets[5*x.val+u.val]!

theorem rhoPi_injective : Function.Injective rhoPi := by
  intro s t h
  funext y x
  have p := congrFun (congrFun h (2*x + 3*y)) y
  unfold rhoPi at p
  have idx : ∀ x y : Fin 5, y + 3*(2*x + 3*y) = x := by decide
  simp only [idx] at p
  exact rotate_injective _ p

def chi (s : State) : State := fun y x =>
  s y x ^^^ ((~~~(s y (x+1))) &&& s y (x+2))

def cb (a b c : Bool) := a ^^ (!b && c)
theorem chi_bits : ∀ a b c d e v w x y z : Bool,
    cb a b c = cb v w x → cb b c d = cb w x y → cb c d e = cb x y z →
    cb d e a = cb y z v → cb e a b = cb z v w → a = v := by decide

theorem chi_injective : Function.Injective chi := by
  intro s t h
  funext y x
  apply bits_ext
  intro i
  have f (u : Fin 5) := congrArg (fun z => bit (z y u) i) h
  simp only [chi,bit,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,
    decide_eq_true i.isLt,Bool.true_and] at f
  have g (a : Fin 5) := f (x+a)
  simp only [add_assoc] at g
  exact chi_bits (bit (s y x) i) (bit (s y (x+1)) i) (bit (s y (x+2)) i)
    (bit (s y (x+3)) i) (bit (s y (x+4)) i) (bit (t y x) i) (bit (t y (x+1)) i)
    (bit (t y (x+2)) i) (bit (t y (x+3)) i) (bit (t y (x+4)) i)
    (f x) (g 1) (g 2) (by simpa only [show (3:Fin 5)+2=0 by decide, add_zero] using g 3)
    (by simpa only [show (4:Fin 5)+1=0 by decide, add_zero] using g 4)

def iota (c : Lane) (s : State) : State := fun y x =>
  s y x ^^^ (if y = 0 ∧ x = 0 then c else 0)

theorem iota_injective (c : Lane) : Function.Injective (iota c) := by
  intro s t h
  funext y x
  exact (BitVec.xor_left_inj _).mp (congrFun (congrFun h y) x)

def save (s : State) : State :=
  let buf := Vector.ofFn fun y => Vector.ofFn (s y)
  fun y x => (buf.get y).get x

theorem save_eq (s : State) : save s = s := by
  funext y x
  unfold save
  have eq (f : Fin 5 → Lane) : (Vector.ofFn f).get x = f x := Vector.getElem_ofFn x.isLt
  have e : (Vector.ofFn fun z => Vector.ofFn (s z)).get y = Vector.ofFn (s y) :=
    Vector.getElem_ofFn y.isLt
  rw [e,eq]

def round (s : State) (c : Lane) := save (iota c (chi (save (rhoPi (theta s)))))

theorem round_injective (c : Lane) : Function.Injective (fun s => round s c) := by
  intro s t h
  simp only [round,save_eq] at h
  exact theta_injective (rhoPi_injective (chi_injective (iota_injective _ h)))

def constants : List Lane := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]


abbrev Grid := Vector (Vector Lane 5) 5
def freeze (s : State) : Grid := Vector.ofFn fun y => Vector.ofFn (s y)
def grid (a : Grid) : State := fun y x => (a.get y).get x

theorem grid_freeze (s : State) : grid (freeze s) = s := save_eq s

def step (b : Grid) (c : Lane) : Grid :=
  let s := grid b
  let col := Vector.ofFn (parity s)
  let v := Vector.ofFn fun x : Fin 5 => col.get (x-1) ^^^ (col.get (x+1)).rotateLeft 1
  let a := freeze (rhoPi (fun y x => s y x ^^^ v.get x))
  freeze (iota c (chi (grid a)))

theorem step_eq (b : Grid) (c : Lane) : grid (step b c) = round (grid b) c := by
  have get (f : Fin 5 → Lane) (i : Fin 5) : (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt
  simp only [step,grid_freeze,round,save_eq,theta,get,change]

theorem steps_eq (cs : List Lane) (b : Grid) :
    grid (cs.foldl step b) = cs.foldl round (grid b) := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih => rw [List.foldl_cons,List.foldl_cons,ih,step_eq]

@[inline] def permute (s : State) := grid (constants.foldl step (freeze s))


theorem rounds_injective (cs : List Lane) : Function.Injective (fun s => cs.foldl round s) := by
  induction cs with
  | nil => exact Function.injective_id
  | cons c cs ih => exact ih.comp (round_injective c)

theorem permute_injective : Function.Injective permute := by
  intro a b h
  simp only [permute,steps_eq,grid_freeze] at h
  exact rounds_injective constants h

theorem returns (s : State) : ∃ n : ℕ, 0 < n ∧ permute^[n] s = s := by
  letI : Fintype Lane := Fintype.ofEquiv (Fin (2^64))
    ⟨fun x => ⟨x⟩, fun b => b.toFin, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨a,b,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => permute^[n] s)
  have step (i j : ℕ) (lt : i < j) (h : permute^[j] s = permute^[i] s) :
      ∃ n : ℕ, 0 < n ∧ permute^[n] s = s := by
    refine ⟨j-i,by omega,permute_injective.iterate i ?_⟩
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le lt.le,h]
  rcases ne.lt_or_gt with lt|gt
  · exact step a b lt e.symm
  · exact step b a gt e

end VCB.Keccak

#print axioms VCB.Keccak.bits_ext
#print axioms VCB.Keccak.rot_bit
#print axioms VCB.Keccak.rotate_injective
#print axioms VCB.Keccak.theta_at
#print axioms VCB.Keccak.theta_parity
#print axioms VCB.Keccak.twice
#print axioms VCB.Keccak.trivial_relation
#print axioms VCB.Keccak.theta_injective
#print axioms VCB.Keccak.rhoPi_injective
#print axioms VCB.Keccak.chi_bits
#print axioms VCB.Keccak.chi_injective
#print axioms VCB.Keccak.iota_injective
#print axioms VCB.Keccak.save_eq
#print axioms VCB.Keccak.round_injective
#print axioms VCB.Keccak.grid_freeze
#print axioms VCB.Keccak.step_eq
#print axioms VCB.Keccak.steps_eq
#print axioms VCB.Keccak.rounds_injective
#print axioms VCB.Keccak.permute_injective
#print axioms VCB.Keccak.returns
