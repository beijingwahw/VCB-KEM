import V5Refresh
import V5Dynamic

/-! One-key ideal sampling at typed labels. The table indexed by coins
is retained across all calls. No premise states that a hash of a seed
is uniform. The sampling replacement below is a separate game cost. -/
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5
open VCB.V5Wire Finset

abbrev Secrets5 := Fin 84 → ColumnBits
abbrev Base5 := Word × Mat × Secrets5
abbrev Ideal5 := Base5 × Table5

def selectLabels (h : Hash) (g : Base5 → ℝ) :=
  avg fun d : Word => avg fun a : Word → Mat => avg fun u : Word → Secrets5 =>
    g (d,a (derive h "rho" d),u (derive h "sigma" d))

theorem label_law (h : Hash) (g : Base5 → ℝ) : selectLabels h g = avg g := by
  unfold selectLabels
  have inner (d : Word) (a : Mat) :
      avg (fun u : Word → Secrets5 => g (d,a,u (derive h "sigma" d))) =
      avg (fun z => g (d,a,z)) := selected_row _ (fun z => g (d,a,z))
  have outer (d : Word) :
      avg (fun a : Word → Mat => avg fun z => g (d,a (derive h "rho" d),z)) =
      avg (fun a : Mat => avg fun z => g (d,a,z)) := selected_row _ (fun a => avg fun z => g (d,a,z))
  simp_rw [inner,outer]
  conv_rhs => rw [← avg_joint (fun d (p : Mat × Secrets5) => g (d,p))]
  exact congrArg avg (funext fun d => avg_joint (fun a z => g (d,a,z)))

def baseColumns (b : Base5) : Columns := fun i => keySample b.2.1 (b.2.2 i)
def basePK (h : Hash) (b : Base5) (t : Columns) : Public := (derive h "rho" b.1,b.2.1,t)
def render (pk : Public) : Render := fun m v =>
  serialize (jointSample pk.2.1 pk.2.2 v + signal (levels m))

def public5 (h : Hash) (k : Ideal5) := basePK h k.1 (baseColumns k.1)
def enc5 (h : Hash) (k : Ideal5) := withCoins (render (public5 h k)) k.2
def dec5 (k : Ideal5) := recover false (fun i j => cbd ((k.1.2.2 i).1 j))

def actualSecrets (x : Stream) (d : Word) : Secrets5 :=
  fun i => (fun j => bits x d "s" i.val j.val, fun j => bits x d "e" i.val j.val)
def actualJoint (x : Stream) : Table5 :=
  fun c => (fun i => bits x c "r" 0 i.val, fun i => bits x c "e1" 0 i.val,
    fun i => bits x c "e2" i.val 0)
def realize (x : Stream) (h : Hash) (n : ℕ) (d : Word) : Ideal5 :=
  ((d,fromPrefix n (sample x) (derive h "rho" d),actualSecrets x (derive h "sigma" d)),actualJoint x)

def instance5 (x : Stream) (h : Hash) (n : ℕ) : System Word :=
  scheme id (fun _ => x) x h n

theorem build_fixed (x : Stream) (h : Hash) (n : ℕ) (d : Word) :
    build x h n d = publicKey (instance5 x h n) d x := build_eq id (fun _ => x) x h n d

theorem realized_key (x : Stream) (h : Hash) (n : ℕ) (d : Word) :
    public5 h (realize x h n d) = build x h n d := by
  have eq (a : Mat) (sigma : Word) :
      (fun i => keySample a (actualSecrets x sigma i)) = keyColumns x sigma a :=
    funext (key_sample_eq x sigma a)
  rw [build_fixed]
  unfold public5 basePK baseColumns realize
  dsimp only
  rw [eq]
  rfl

theorem realized_program (x : Stream) (h : Hash) (n : ℕ) (d : Word) :
    enc5 h (realize x h n d) = sealWire x (build x h n d) ∧
    dec5 (realize x h n d) = recover true (privateKey x h d) := by
  constructor
  · funext m c
    unfold enc5 withCoins render
    rw [realized_key]
    change serialize (jointSample _ _ (actualJoint x c) + _) = _
    rw [show ∀ a t, jointSample a t (actualJoint x c) = jointRows x c a t from
      joint_sample_eq x c, sealWire,makeRows_eq]
  · have eq : (fun i j => cbd (((realize x h n d).1.2.2 i).1 j)) =
        secrets x (derive h "sigma" d) := by
      funext i j
      exact cbd_bits _ _ _ _ _
    funext c
    rw [dec5,eq,private_eq,recover_eq]

variable {Z : Type} [Fintype Z]

def typedWin (h : Hash) (a : Player Z) (q : ℕ) (k : Ideal5) :=
  avg (realWin (a (public5 h k)) (enc5 h k) (dec5 k) q)

def labelGame (h : Hash) (a : Player Z) (q : ℕ) :=
  selectLabels h (fun b => avg fun t => typedWin h a q (b,t))

theorem label_success (h : Hash) (a : Player Z) (q : ℕ) :
    labelGame h a q = success (fun k => a (public5 h k)) (enc5 h) dec5 q := by
  rw [labelGame,label_law,avg_joint]
  rfl

theorem sampled_success (x : Stream) (h : Hash) (n : ℕ) (a : Player Z) (q : ℕ) :
    sampled (instance5 x h n) a q = avg fun d => typedWin h a q (realize x h n d) := by
  apply congrArg (avg (Ω:=Word))
  funext d
  have de : recover true = recover false := funext fun sk => funext (recover_eq sk)
  unfold typedWin
  rw [realized_key,(realized_program x h n d).1,(realized_program x h n d).2,de,
    private_eq,build_fixed,sealWire_eq (instance5 x h n) x _ rfl]
  simp only [enc, dec, instance5, scheme, id_eq]

def freshAt (a : Player Z) (q : ℕ) (pk : Public) := freshMass (a pk) (render pk) q

def stage (h : Hash) (a : Player Z) (q i : ℕ) :=
  avg fun b : Base5 => avg fun t : Columns =>
    freshAt a q (basePK h b (mix (baseColumns b) t i))

def last5 (h : Hash) (a : Player Z) (q : ℕ) :=
  avg fun b : Base5 => avg fun t : Columns =>
    let pk := basePK h b t
    avg fun w : Table5 => uniformLast (a pk) (withCoins (render pk) w) q levels

theorem stage_zero (h : Hash) (a : Player Z) (q : ℕ) :
    stage h a q 0 = avg (fun b => freshAt a q (basePK h b (baseColumns b))) := by
  simp only [stage,start_columns,avg_const]

theorem stage_change (h : Hash) (a : Player Z) (q : ℕ) (i : Fin 84) :
    stage h a q (i.val + 1) = avg fun b : Base5 => avg fun t : Columns =>
      freshAt a q (basePK h b (Function.update (mix (baseColumns b) t i.val) i (t i))) := by
  simp only [stage,one_column]

theorem stage_joint (h : Hash) (a : Player Z) (q : ℕ) :
    stage h a q 84 = avg fun b : Base5 => avg fun t : Columns =>
      freshAt a q (basePK h b t) := by
  simp only [stage,end_columns]

theorem last5_bound (h : Hash) (a : Player Z) (q : ℕ) : last5 h a q ≤ mu :=
  avg_bound fun _ => avg_bound fun _ => avg_bound fun _ => uniform_bound _ _ _ _

def diffs (h : Hash) (a : Player Z) (q : ℕ) := transitions (stage h a q) (last5 h a q)

theorem split_mean {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    avg f = avg fun a => avg fun b => f (a,b) :=
  (avg_joint (fun a b => f (a,b))).symm

theorem mass_step (h : Hash) (a : Player Z) (q : ℕ) (b : Base5) :
    avg (fun t : Table5 => guess (a (public5 h (b,t))) (enc5 h (b,t)) q) ≤
      2 * freshAt a q (basePK h b (baseColumns b)) + rowLoss q :=
  refreshed_upper (a (basePK h b (baseColumns b))) (render (basePK h b (baseColumns b))) q

theorem mass_zero (h : Hash) (a : Player Z) (q : ℕ) :
    measured (fun k => a (public5 h k)) (enc5 h) q ≤
      2 * stage h a q 0 + rowLoss q := by
  rw [stage_zero, measured, split_mean]
  exact lift_mean (mass_step h a q)

theorem reduced_mass (h : Hash) (a : Player Z) (q : ℕ) :
    measured (fun k => a (public5 h k)) (enc5 h) q ≤
      2 * (mu + diffs h a q) + rowLoss q := by
  have u := (abs_le.mp (transitions_bound (stage h a q) (last5 h a q))).2
  have he : stage h a q 0 ≤ mu + diffs h a q :=
    (sub_le_iff_le_add'.mp u).trans (add_le_add (last5_bound h a q) le_rfl)
  exact (mass_zero h a q).trans (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl)

def typedCost (x : Stream) (h : Hash) (n : ℕ) (a : Player Z) (q : ℕ) :=
  let b := instance5 x h n
  XOF.stages (labelGame h a q) (sampled b a q) (valid b a q) (fixed b a q)

def total5 (x : Stream) (h : Hash) (n : ℕ) (p : Policy Z) (pre q : ℕ) :=
  let b := instance5 x h n
  let a := delayed p pre
  pre * mu + fixedError b h + (coinCost b a q h +
    (2^256 * errorRate (enc5 h) dec5 +
      2 * q * √(2 * (mu + diffs h a q) + rowLoss q + mu512) + typedCost x h n a q))

theorem seeded_bound (x : Stream) (h : Hash) (n : ℕ) (p : Policy Z) (pre q : ℕ) :
    |preGame (instance5 x h n) p pre q h - 1/2| ≤ total5 x h n p pre q := by
  let a := delayed p pre
  let b := instance5 x h n
  refine (abs_sub_le _ (concrete b a q h) _).trans (add_le_add (pre_coupling b p pre q h) ?_)
  refine (abs_sub_le _ (fixed b a q) _).trans (add_le_add le_rfl ?_)
  refine XOF.staged_ind_cca (sampled b a q) (valid b a q) (fixed b a q) ?_
  rw [label_success]
  exact (family _ _ _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add (reduced_mass h a q) le_rfl)) (by positivity)))

end VCB.QGame.Joint.V5
end

#print axioms VCB.QGame.Joint.V5.label_law
#print axioms VCB.QGame.Joint.V5.build_fixed
#print axioms VCB.QGame.Joint.V5.realized_key
#print axioms VCB.QGame.Joint.V5.realized_program
#print axioms VCB.QGame.Joint.V5.label_success
#print axioms VCB.QGame.Joint.V5.sampled_success
#print axioms VCB.QGame.Joint.V5.stage_zero
#print axioms VCB.QGame.Joint.V5.stage_change
#print axioms VCB.QGame.Joint.V5.stage_joint
#print axioms VCB.QGame.Joint.V5.last5_bound
#print axioms VCB.QGame.Joint.V5.split_mean
#print axioms VCB.QGame.Joint.V5.mass_step
#print axioms VCB.QGame.Joint.V5.mass_zero
#print axioms VCB.QGame.Joint.V5.reduced_mass
#print axioms VCB.QGame.Joint.V5.seeded_bound
