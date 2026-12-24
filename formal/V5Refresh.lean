import V5History

/-! Changing one ephemeral randomness row. The reference path is
independent of the fresh coin index. No injectivity of the coin table
or independence of the reference path from the public table is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5
open VCB.V5Wire Finset

variable {Z : Type} [Fintype Z]
abbrev Draw5 := Draw Word Wire
abbrev Table5 := Word → JointBits
abbrev Render := Word → JointBits → Wire

def withCoins (f : Render) (t : Table5) : Encrypt Wire := fun m k => f m (t k)

def coinMask (r : Word → Word) (k : Word) (v : Space Word Wire Z) : Bool :=
  match v.1 with
  | .inl (m,_) => decide (r m = k)
  | .inr _ => false

def work (a : Adversary Word Wire Z) (e : Encrypt Wire) (s : Draw5) (c : Wire)
    (q : ℕ) (k : Word) : ℝ :=
  cost (coinMask s.r k) (path a (starView s c) (starOracle e s c)) q

theorem work_mean (a : Adversary Word Wire Z) (e : Encrypt Wire) (s : Draw5) (c : Wire)
    (q : ℕ) : avg (work a e s c q) ≤ q * mu := by
  have h : ∑ k, work a e s c q k ≤ (q:ℝ) := by
    apply tag_cost _ _ _ (fun i => unit_walk _ (a.unit _) _ _ i)
    rintro ⟨⟨m,y⟩|v,_,_⟩ k l
    · simp [coinMask]; intro hk hl; exact hk.symm.trans hl
    · simp [coinMask]
  rw [avg, word_count,Nat.cast_pow,Nat.cast_ofNat,mu,mul_one_div]
  exact div_le_div_of_nonneg_right h (by positivity)

omit [Fintype Z] in
theorem only_coin (f : Render) (t : Table5) (s : Draw5) (c : Wire) (v : JointBits) (k : Word)
    (i : Space Word Wire Z) (h : coinMask s.r k i = false) :
    starOracle (withCoins f (Function.update t k v)) s c i.1 =
      starOracle (withCoins f t) s c i.1 := by
  rcases i with ⟨⟨m,_|y⟩|z,_,_⟩
  · rfl
  · have ne : s.r m ≠ k := by simpa [coinMask] using h
    simp [starOracle,sim,answer,image,withCoins,Function.update_of_ne ne]
  · rfl

theorem path_change (a : Adversary Word Wire Z) (f : Render) (t : Table5) (v : JointBits)
    (s : Draw5) (c : Wire) (q : ℕ) (k : Word) :
    |atStar a (withCoins f (Function.update t k v)) q s c s.m -
      atStar a (withCoins f t) q s c s.m| ≤
      2 * √(q:ℝ) * √(work a (withCoins f t) s c q k) := by
  let u := gate (Z:=Z) (starOracle (withCoins f (Function.update t k v)) s c)
  let w := gate (Z:=Z) (starOracle (withCoins f t) s c)
  let p := coinMask (Z:=Z) s.r k
  let win := fun i : Space Word Wire Z => row s.m i.1
  let x := a.start (starView s c)
  let g := a.next (starView s c)
  have agree (i) : p (u i) = true ∧ p (w i) = true ∨ u i = w i := by
    cases h : coinMask s.r k i
    · right
      change access _ i = access _ i
      rw [access,access,only_coin _ _ _ _ _ _ _ h]
    · exact Or.inl ⟨h,h⟩
  let B := 2 * √(q:ℝ) * √(work a (withCoins f t) s c q k)
  have stepBound (i : ℕ) (hi : i ∈ range q) :
      |mass (project win (walk x g u i)) - mass (project win (walk x g w i))| ≤ B := by
    have le := (mem_range.mp hi).le
    have mon : cost p (walk x g w) i ≤ cost p (walk x g w) q :=
      sum_le_sum_of_subset_of_nonneg (range_mono le) fun _ _ _ => pos _
    refine (game_bound u w p win agree x (a.unit _) g i).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr le))
      (by norm_num)) (Real.sqrt_le_sqrt mon) (by positivity) (by positivity)
  change |cost win (walk x g u) q / q - cost win (walk x g w) q / q| ≤ B
  by_cases hq : q = 0
  · simp [hq,B]
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q),
    div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hq : (0:ℝ)<q)]
  unfold cost
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum stepBound).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

def seedLoss (q : ℕ) := 2 * q * √mu

theorem fresh_change (a : Adversary Word Wire Z) (f : Render) (t : Table5) (v : JointBits)
    (s : Draw5) (c : Wire) (q : ℕ) :
    |avg (fun k => atStar a (withCoins f (Function.update t k v)) q s c s.m) -
      atStar a (withCoins f t) q s c s.m| ≤ seedLoss q := by
  rw [← avg_const (Ω:=Word) (atStar a (withCoins f t) q s c s.m)]
  refine (avg_gap _ _ (work a (withCoins f t) s c q) (2 * √(q:ℝ))
    (by positivity) (fun _ => cost_nonneg _ _ _) (path_change a f t v s c q)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (work_mean _ _ _ _ _))
    (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _),← mul_assoc, mul_assoc 2, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rfl

def trade {A B : Type} [DecidableEq A] (i : A) (p : (A → B) × B) :=
  (Function.update p.1 i p.2, p.1 i)

theorem trade_twice {A B : Type} [DecidableEq A] (i : A) :
    Function.Involutive (trade (B:=B) i) := by
  rintro ⟨t,v⟩; simp [trade]

theorem selected_row {A B : Type} [DecidableEq A] [Fintype A] [Fintype B] [Nonempty B]
    (i : A) (g : B → ℝ) :
    avg (fun t : A → B => g (t i)) = avg g := by
  rw [refresh (trade i) (trade_twice i)]
  simp only [trade, Function.update_self,avg_const]

def tradeIndex (p : Draw5 × Word) := ({p.1 with coins := p.2},p.1.coins)

def freshMass (a : Adversary Word Wire Z) (f : Render) (q : ℕ) :=
  avg fun t : Table5 => avg fun v : JointBits => avg fun s : Draw5 =>
    atStar a (withCoins f t) q s (f s.m v) s.m

theorem refresh_identity (a : Adversary Word Wire Z) (f : Render) (q : ℕ) :
    avg (fun t : Table5 => guess a (withCoins f t) q) =
      avg (fun t : Table5 => avg fun v : JointBits => avg fun s : Draw5 => avg fun k =>
        atStar a (withCoins f (Function.update t k v)) q s (f s.m v) s.m) := by
  let F := fun (s : Draw5) (t : Table5) (v : JointBits) (k : Word) =>
    atStar a (withCoins f (Function.update t k v)) q s (f s.m v) s.m
  have rekey (s : Draw5) :
      avg (fun t : Table5 => extract a (withCoins f t) q s s.m) =
      avg (fun t => avg (fun v => F s t v s.coins)) := by
    rw [refresh (trade s.coins) (trade_twice _)]
    apply congrArg avg
    funext t
    apply congrArg avg
    funext v
    rw [← honest_star]
    have he : challenge (withCoins f (Function.update t s.coins v)) s = f s.m v := by
      simp [challenge,withCoins]
    change atStar a (withCoins f (Function.update t s.coins v)) q s
      (challenge (withCoins f (Function.update t s.coins v)) s) s.m = _
    rw [he]
  have swap (s : Draw5) :
      avg (fun k : Word => avg fun t => avg fun v => F s t v k) =
      avg (fun t => avg fun v => avg fun k => F s t v k) := by
    rw [avg_comm]
    exact congrArg avg (funext fun _ => avg_comm _)
  unfold guess
  rw [avg_comm]
  simp_rw [rekey]
  rw [refresh tradeIndex (fun _ => rfl)]
  change avg (fun s => avg fun k => avg fun t => avg fun v => F s t v k) = _
  simp_rw [swap]
  rw [avg_comm (fun s : Draw5 => fun t => avg fun v => avg fun k => F s t v k)]
  have reorder (t : Table5) : avg (fun s => avg fun v => avg fun k => F s t v k) =
      avg (fun v => avg fun s => avg fun k => F s t v k) := avg_comm _
  simp_rw [reorder]
  rfl

theorem seed_refresh (a : Adversary Word Wire Z) (f : Render) (q : ℕ) :
    |avg (fun t : Table5 => guess a (withCoins f t) q) - freshMass a f q| ≤ seedLoss q := by
  rw [refresh_identity]
  exact mean_gap fun t => mean_gap fun v => mean_gap fun s => fresh_change _ _ _ _ _ _ _

theorem amp_bound {I : Type} [Fintype I] (a b : I ≃ I) (p win : I → Bool)
    (agree : ∀ i, p (a i) = true ∧ p (b i) = true ∨ a i = b i)
    (x : Ket I) (hx : ‖x‖=1) (g : ℕ → Gate I) (q : ℕ) :
    √(mass (project win (walk x g a q))) ≤ √(mass (project win (walk x g b q))) +
      2 * √(q : ℝ) * √(cost p (walk x g b) q) := by
  let t := trajectory a b p win agree x hx g q
  have loss := t.measure.amplitude
  have m : ∑ i ∈ range q, ‖t.hit i‖ ^ 2 = cost p (walk x g b) q := by
    simp only [norm_mass]; rfl
  have c := Real.sum_mul_le_sqrt_mul_sqrt (range q) (fun _ => 1) (fun i => ‖t.hit i‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,m] at c
  by_cases hz : q = 0
  · subst q; simp [walk]
  let hop : Hop (Ket I) q (cost p (walk x g b) q / q)
      (mass (project win (walk x g a q))) (mass (project win (walk x g b q))) :=
    ⟨t,by rw [m,mul_div_cancel₀ _ (by exact_mod_cast hz : (q : ℝ) ≠ 0)]⟩
  rw [mul_assoc]
  exact loss.trans (add_le_add le_rfl ((hop.travel q le_rfl).trans (mul_le_mul_of_nonneg_left c (by norm_num))))

theorem path_energy (a : Adversary Word Wire Z) (f : Render) (t : Table5) (v : JointBits)
    (s : Draw5) (c : Wire) (q : ℕ) (k : Word) :
    atStar a (withCoins f (Function.update t k v)) q s c s.m ≤
      2 * atStar a (withCoins f t) q s c s.m + 8 * q * work a (withCoins f t) s c q k := by
  let u := gate (Z:=Z) (starOracle (withCoins f (Function.update t k v)) s c)
  let w := gate (Z:=Z) (starOracle (withCoins f t) s c)
  let p := coinMask (Z:=Z) s.r k
  let win := fun i : Space Word Wire Z => row s.m i.1
  let x := a.start (starView s c)
  let g := a.next (starView s c)
  have agree (i) : p (u i) = true ∧ p (w i) = true ∨ u i = w i := by
    cases h : coinMask s.r k i
    · right
      change access _ i = access _ i
      rw [access,access,only_coin _ _ _ _ _ _ _ h]
    · exact Or.inl ⟨h,h⟩
  let B := 2 * √(q:ℝ) * √(work a (withCoins f t) s c q k)
  have stepBound (i : ℕ) (hi : i ∈ range q) :
      mass (project win (walk x g u i)) ≤ 2 * mass (project win (walk x g w i)) + B^2 * 2 := by
    have le := (mem_range.mp hi).le
    have mon : cost p (walk x g w) i ≤ cost p (walk x g w) q :=
      sum_le_sum_of_subset_of_nonneg (range_mono le) fun _ _ _ => pos _
    have amp := (amp_bound u w p win agree x (a.unit _) g i).trans (add_le_add le_rfl
      (show 2 * √(i:ℝ) * √(cost p (walk x g w) i) ≤ B from
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr le))
          (by norm_num)) (Real.sqrt_le_sqrt mon) (by positivity) (by positivity)))
    have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) amp 2
    rw [Real.sq_sqrt (pos _)] at sq
    nlinarith only [sq, Real.sq_sqrt (pos (project win (walk x g w i))),
      sq_nonneg (√(mass (project win (walk x g w i))) - B)]
  have total := sum_le_sum stepBound
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at total
  have beq : B^2 * 2 = 8 * q * work a (withCoins f t) s c q k := by
    unfold B
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (show 0 ≤ work a (withCoins f t) s c q k from cost_nonneg _ _ _)]
    ring
  by_cases hz : q = 0
  · simp [atStar,hz]
  rw [← beq]
  unfold atStar
  rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz : (0:ℝ)<q),add_mul,
    mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast hz : (q:ℝ) ≠ 0),mul_comm (B^2 * 2)]
  exact total

theorem lift_mean {I : Type} [Fintype I] [Nonempty I] {f g : I → ℝ} {d : ℝ}
    (h : ∀ i, f i ≤ 2 * g i + d) : avg f ≤ 2 * avg g + d := by
  refine (avg_mono h).trans_eq ?_
  rw [avg_add,avg_scale,avg_const]

def rowLoss (q : ℕ) := 8 * q * (q * mu)

theorem refreshed_upper (a : Adversary Word Wire Z) (f : Render) (q : ℕ) :
    avg (fun t : Table5 => guess a (withCoins f t) q) ≤
      2 * freshMass a f q + rowLoss q := by
  rw [refresh_identity]
  refine lift_mean fun t => lift_mean fun v => lift_mean fun s => ?_
  refine (avg_mono (path_energy a f t v s (f s.m v) q)).trans ?_
  rw [avg_add,avg_const,avg_scale]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (work_mean _ _ _ _ _) (by positivity))

end VCB.QGame.Joint.V5
end

#print axioms VCB.QGame.Joint.V5.work_mean
#print axioms VCB.QGame.Joint.V5.only_coin
#print axioms VCB.QGame.Joint.V5.path_change
#print axioms VCB.QGame.Joint.V5.fresh_change
#print axioms VCB.QGame.Joint.V5.trade_twice
#print axioms VCB.QGame.Joint.V5.selected_row
#print axioms VCB.QGame.Joint.V5.refresh_identity
#print axioms VCB.QGame.Joint.V5.seed_refresh
#print axioms VCB.QGame.Joint.V5.amp_bound
#print axioms VCB.QGame.Joint.V5.path_energy
#print axioms VCB.QGame.Joint.V5.lift_mean
#print axioms VCB.QGame.Joint.V5.refreshed_upper
