import V5Experiment

/-! A key switch changes one of the 84 full four-polynomial columns.
The final switch changes the whole 4+84 row sample with shared ephemeral
vector. Every measurement uses the same challenge-dependent simulation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5
open VCB.V5Wire Finset

def mix (t u : Columns) (n : ℕ) : Columns :=
  fun i => if i.val < n then u i else t i

theorem start_columns (t u : Columns) : mix t u 0 = t := by
  funext i; simp [mix]

theorem end_columns (t u : Columns) : mix t u 84 = u := by
  funext i; simp [mix,i.isLt]

theorem one_column (t u : Columns) (i : Fin 84) :
    mix t u (i.val+1) = Function.update (mix t u i.val) i (u i) := by
  funext j
  by_cases h : j = i
  · subst j; simp [mix]
  rw [Function.update_of_ne h]
  have hn : j.val ≠ i.val := fun e => h (Fin.ext e)
  unfold mix
  by_cases hj : j.val < i.val
  · rw [if_pos (by omega), if_pos hj]
  · rw [if_neg (by omega), if_neg hj]

variable {Z K : Type} [Fintype Z]

def starView (s : Draw Word Wire) (c : Wire) : View Wire :=
  (c,s.key,fun y => if y=c then none else some (s.t y none))

def starOracle (e : Encrypt Wire) (s : Draw Word Wire) (c : Wire) : Address Word Wire → Word
  | .inl x => sim e s.r c s.t x
  | .inr (z,y) => s.j z y

def atStar (a : Adversary Word Wire Z) (e : Encrypt Wire) (q : ℕ)
    (s : Draw Word Wire) (c : Wire) (m : Word) :=
  cost (fun v => row m v.1) (path a (starView s c) (starOracle e s c)) q / q

theorem honest_star (a : Adversary Word Wire Z) (e : Encrypt Wire) (q : ℕ)
    (s : Draw Word Wire) (m : Word) :
    atStar a e q s (challenge e s) m = extract a e q s m := by
  have o : starOracle e s (challenge e s) = reference e s := by
    funext x; rcases x with x|⟨z,y⟩ <;> rfl
  unfold atStar
  rw [o]
  rfl

theorem atStar_budget (a : Adversary Word Wire Z) (e : Encrypt Wire) (q : ℕ)
    (s : Draw Word Wire) (c : Wire) : ∑ m, atStar a e q s c m ≤ 1 := by
  unfold atStar
  rw [← sum_div]
  by_cases hz : q = 0
  · simp [hz]
  rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz : (0:ℝ)<q),one_mul]
  apply tag_cost _ _ _ (fun i => unit_walk _ (a.unit _) _ _ i)
  rintro ⟨x,y,u⟩ l r
  rcases x with ⟨m,_⟩|x
  · simp [row]; intro hl hr; exact hl.symm.trans hr
  · simp [row]

def exchange (p : Draw Word Wire × Word) : Draw Word Wire × Word :=
  ({p.1 with m := p.2}, p.1.m)

def uniformLast (a : Adversary Word Wire Z) (e : Encrypt Wire) (q : ℕ)
    (levels : Word → Levels) :=
  avg fun s : Draw Word Wire => avg fun w : Rows =>
    atStar a e q s (serialize (w + signal (levels s.m))) s.m

theorem uniform_bound (a : Adversary Word Wire Z) (e : Encrypt Wire) (q : ℕ)
    (levels : Word → Levels) : uniformLast a e q levels ≤ mu := by
  unfold uniformLast
  rw [refresh exchange (fun _ => rfl)]
  refine avg_bound fun s => ?_
  have h := masked_guess (fun m => Equiv.addRight (signal (levels m)))
    (fun w => atStar a e q s (serialize w)) (fun _ => atStar_budget _ _ _ _ _)
  conv_rhs at h => rw [word_count,Nat.cast_pow,Nat.cast_ofNat]
  unfold avg
  rw [← sum_div]
  exact h

/-- Each coefficient consumes two independent fair bits in the ideal
MLWE experiments. Every column has its own secret and error. -/
abbrev Noise := Fin 256 → Bool × Bool
abbrev NoiseVec := Fin 4 → Noise
abbrev ColumnBits := NoiseVec × NoiseVec
abbrev JointBits := NoiseVec × NoiseVec × (Fin 84 → Noise)

def cbd (v : Noise) : Poly := fun k =>
  ⟨((v k).1.toNat + 3329 - (v k).2.toNat) % 3329, Nat.mod_lt _ (by decide)⟩

def bits (x : Stream) (d : Word) (label : String) (i j : ℕ) : Noise :=
  let t := XOF.tag label
  let raw := sample x ([t.length.toUInt8] ++ t ++ bytes 32 d.toNat ++ [i.toUInt8,j.toUInt8]) 64
  fun k =>
    let w := (raw[k.val / 4]?.getD 0).toNat / 4^(k.val % 4)
    (decide (w%2 = 1), decide ((w/2)%2 = 1))

theorem cbd_bits (x : Stream) (d : Word) (label : String) (i j : ℕ) :
    cbd (bits x d label i j) = poly x d label i j := by
  have aux (n : ℕ) : (decide (n%2 = 1)).toNat = n%2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h]
  funext k
  apply Fin.ext
  simp only [cbd, bits, poly, aux]

def keySample (a : Mat) (v : ColumnBits) : Vec :=
  fun j => dot (a j) (fun k => cbd (v.1 k)) + cbd (v.2 j)

def jointSample (a : Mat) (t : Columns) (v : JointBits) : Rows :=
  let r : Vec := fun i => cbd (v.1 i)
  (fun i => dot (fun j => a j i) r + cbd (v.2.1 i),
   fun i => dot (t i) r + cbd (v.2.2 i))

theorem key_sample_eq (x : Stream) (d : Word) (a : Mat) (i : Fin 84) :
    keySample a (fun j => bits x d "s" i.val j.val, fun j => bits x d "e" i.val j.val) =
      keyColumns x d a i := by
  unfold keySample keyColumns secrets
  simp only [cbd_bits]

theorem joint_sample_eq (x : Stream) (d : Word) (a : Mat) (t : Columns) :
    jointSample a t (fun i => bits x d "r" 0 i.val, fun i => bits x d "e1" 0 i.val,
      fun i => bits x d "e2" i.val 0) = jointRows x d a t := by
  simp only [jointSample, cbd_bits, jointRows]

/-- The first factor indexes the public oracle. The product average
draws the hidden column bits, ephemeral bits, A and replacement columns
independently. Transition from seed-derived randomness is charged separately. -/
abbrev Tape (K : Type) := K × (Fin 84 → ColumnBits) × JointBits × Mat × Columns

def pkAt (b : System K) (w : Tape K) (t : Columns) : Public :=
  (b.rho (b.seed w.1),w.2.2.2.1,t)

def initial (w : Tape K) : Columns :=
  fun i => keySample w.2.2.2.1 (w.2.1 i)

def atColumn (w : Tape K) (i : ℕ) :=
  mix (initial w) w.2.2.2.2 i

def evaluate (b : System K) (a : Player Z) (q : ℕ) (w : Tape K) (t : Columns) :=
  let pk := pkAt b w t
  let e := encrypt b (b.oracle w.1) pk
  avg fun s : Draw Word Wire =>
    let rows := jointSample w.2.2.2.1 t w.2.2.1
    atStar (a pk) e q s (serialize (rows + signal (b.levels s.m))) s.m

variable [Fintype K]

def columnGame (b : System K) (a : Player Z) (q i : ℕ) :=
  avg fun w : Tape K => evaluate b a q w (atColumn w i)

def jointGame (b : System K) (a : Player Z) (q : ℕ) :=
  avg fun w : Tape K =>
    let pk := pkAt b w w.2.2.2.2
    uniformLast (a pk) (encrypt b (b.oracle w.1) pk) q b.levels

theorem column_zero (b : System K) (a : Player Z) (q : ℕ) :
    columnGame b a q 0 = avg (fun w => evaluate b a q w (initial w)) := by
  unfold columnGame atColumn
  simp only [start_columns]

theorem adjacent (b : System K) (a : Player Z) (q : ℕ) (i : Fin 84) :
    columnGame b a q (i.val + 1) =
      avg (fun w => evaluate b a q w
        (Function.update (atColumn w i.val) i (w.2.2.2.2 i))) := by
  unfold columnGame atColumn
  simp only [one_column]

theorem before_joint (b : System K) (a : Player Z) (q : ℕ) :
    columnGame b a q 84 = avg (fun w : Tape K => evaluate b a q w w.2.2.2.2) := by
  unfold columnGame atColumn
  simp only [end_columns]

variable [Nonempty K]

theorem after_joint (b : System K) (a : Player Z) (q : ℕ) :
    jointGame b a q ≤ mu := by
  exact avg_bound fun _ => uniform_bound _ _ _ _

def hybridCost (b : System K) (a : Player Z) (q : ℕ) :=
  transitions (columnGame b a q) (jointGame b a q)

theorem bound_game_zero (b : System K) (a : Player Z) (q : ℕ) :
    columnGame b a q 0 ≤ mu + hybridCost b a q := by
  have h := (abs_le.mp (transitions_bound (columnGame b a q) (jointGame b a q))).2
  unfold hybridCost
  linarith only [h, after_joint b a q]

def observedMass (b : System K) (a : Player Z) (q : ℕ) :=
  measured (player b a) (enc b b.oracle) q

def seedCost (b : System K) (a : Player Z) (q : ℕ) :=
  |observedMass b a q - columnGame b a q 0|

def gameBound (b : System K) (a : Player Z) (q : ℕ) :=
  2^256 * errorRate (enc b b.oracle) (dec b b.oracle) +
    2 * q * √(mu + hybridCost b a q + seedCost b a q + mu512) + xofCost b a q

/-- All differences are computed from games. No claim of smallness follows
without distributional bounds for the supplied sampling tapes and stream. -/
theorem challenge_first (b : System K) (a : Player Z) (q : ℕ) :
    |fixed b a q - 1/2| ≤ gameBound b a q := by
  have h : observedMass b a q ≤ mu + hybridCost b a q + seedCost b a q := by
    unfold seedCost
    linarith only [bound_game_zero b a q, le_abs_self (observedMass b a q - columnGame b a q 0)]
  refine XOF.staged_ind_cca (sampled b a q) (valid b a q) (fixed b a q) ?_
  rw [ideal_eq]
  exact (family _ _ _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add h le_rfl)) (by positivity)))

theorem adaptive_fixed (b : System K) (a : Player Z) (q pre : ℕ) {win : ℝ}
    (early : Early pre win (fixed b a q)) :
    |win - 1/2| ≤ earlyLoss pre + gameBound b a q :=
  (abs_sub_le win (fixed b a q) (1/2)).trans
    (add_le_add early.loss (challenge_first b a q))

/-- Optional seed coupling keeps the original amplitude form but both
endpoints now refer to the same scheme and the same public-key strategy. -/
theorem adaptive_seeded {E : Type} [NormedAddCommGroup E]
    (b : System K) (a : Player Z) (q pre calls : ℕ) {win : ℝ}
    (early : Early pre win (fixed b a q))
    (seeds : Seeds E calls (observedMass b a q) (columnGame b a q 0)) :
    |win - 1/2| ≤ earlyLoss pre + (2^256 * errorRate (enc b b.oracle) (dec b b.oracle) +
      2 * q * √((√(mu + hybridCost b a q) + 2 * calls * √mu)^2 + mu512) + xofCost b a q) := by
  have amp := (seeds.toHop.amplitude (by unfold mu; positivity)).trans
    (add_le_add (Real.sqrt_le_sqrt (bound_game_zero b a q)) le_rfl)
  have mg := pow_le_pow_left₀ (Real.sqrt_nonneg _) amp 2
  unfold observedMass at mg
  rw [Real.sq_sqrt (guess_pos _ _ _)] at mg
  refine (abs_sub_le win (fixed b a q) (1/2)).trans (add_le_add early.loss ?_)
  refine XOF.staged_ind_cca (sampled b a q) (valid b a q) (fixed b a q) ?_
  rw [ideal_eq]
  exact (family _ _ _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add mg le_rfl)) (by positivity)))

end VCB.QGame.Joint.V5
end

#print axioms VCB.QGame.Joint.V5.start_columns
#print axioms VCB.QGame.Joint.V5.end_columns
#print axioms VCB.QGame.Joint.V5.one_column
#print axioms VCB.QGame.Joint.V5.honest_star
#print axioms VCB.QGame.Joint.V5.atStar_budget
#print axioms VCB.QGame.Joint.V5.uniform_bound
#print axioms VCB.QGame.Joint.V5.cbd_bits
#print axioms VCB.QGame.Joint.V5.key_sample_eq
#print axioms VCB.QGame.Joint.V5.joint_sample_eq
#print axioms VCB.QGame.Joint.V5.column_zero
#print axioms VCB.QGame.Joint.V5.adjacent
#print axioms VCB.QGame.Joint.V5.before_joint
#print axioms VCB.QGame.Joint.V5.after_joint
#print axioms VCB.QGame.Joint.V5.bound_game_zero
#print axioms VCB.QGame.Joint.V5.challenge_first
#print axioms VCB.QGame.Joint.V5.adaptive_fixed
#print axioms VCB.QGame.Joint.V5.adaptive_seeded
