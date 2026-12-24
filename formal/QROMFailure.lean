import QROMReduction

/-! An additive alternative to the measured fault term. Charge a table
with even one bad coin row at most one, before applying the query bound. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024
noncomputable section
namespace VCB.QGame.Joint
open Finset

variable {M C Z : Type} [Fintype M] [Fintype C] [Fintype Z]
  [DecidableEq M] [DecidableEq C]

def exchange (m : M) (p : Draw M C × Word) : Draw M C × Word :=
  ({p.1 with r := Function.update p.1.r m p.2}, p.1.r m)

omit [Fintype M] [Fintype C] [DecidableEq C] in
theorem exchange_twice (m : M) : Function.Involutive (exchange (C:=C) m) := by
  rintro ⟨s,v⟩; simp [exchange]

def bad (enc : M → Word → C) (dec : C → M) (m : M) (v : Word) : ℝ :=
  if dec (enc m v) = m then 0 else 1

def loss (enc : M → Word → C) (dec : C → M) := ∑ m, avg (bad enc dec m)
def charge (enc : M → Word → C) (dec : C → M) (s : Draw M C) :=
  ∑ m, bad enc dec m (s.r m)

theorem charge_avg [Nonempty M] (enc : M → Word → C) (dec : C → M) :
    avg (charge enc dec) = loss enc dec := by
  have rowAvg (m : M) :
      avg (fun s : Draw M C => bad enc dec m (s.r m)) = avg (bad enc dec m) := by
    rw [refresh (exchange m) (exchange_twice m)]
    simp only [exchange,Function.update_self,avg_const]
  unfold charge loss
  simp_rw [← rowAvg]
  unfold avg
  rw [sum_comm,sum_div]

omit [Fintype C] [DecidableEq C] in
theorem charge_pos (enc : M → Word → C) (dec : C → M) (s : Draw M C) :
    0 ≤ charge enc dec s := by
  refine sum_nonneg fun i _ => ?_
  unfold bad; split <;> norm_num

def narrow (s : Draw M C) (x : Address M C) := row s.m x || privateRow s.z x

omit [Fintype C] in
theorem clean (enc : M → Word → C) (dec : C → M) (s : Draw M C)
    (low : charge enc dec s < 1) : flagged enc dec s = narrow s := by
  have good (m : M) : dec (image enc s.r m) = m := by
    by_contra e
    have h : bad enc dec m (s.r m) ≤ charge enc dec s :=
      single_le_sum (f:=fun i => bad enc dec i (s.r i)) (by
        intro i _; dsimp only [bad]; split <;> norm_num) (mem_univ m)
    unfold image at e
    rw [bad,if_neg e] at h
    exact (not_lt_of_ge h) low
  funext x
  have no : fault enc dec s x = false := by
    rcases x with ⟨m,_|c⟩|⟨z,c⟩
    · rfl
    · simp only [fault,decide_eq_false_iff_not]
      rintro ⟨_,rfl,h⟩; exact h (good m)
    · rfl
  simp [flagged,narrow,no]

omit [DecidableEq M] [DecidableEq C] in
theorem interval (a : Adversary M C Z) (q : ℕ) (v : View C)
    (o : Address M C → Word) (b : Bool) :
    0 ≤ score b (acceptProb a q v o) ∧ score b (acceptProb a q v o) ≤ 1 := by
  have n : ‖path a v o q‖ = 1 := unit_walk _ (a.unit _) _ _ _
  have split := split_norm (a.yes v) (path a v o q)
  rw [n,one_pow,norm_mass,norm_mass] at split
  have u := pos (project (a.yes v) (path a v o q))
  have w := pos (project (other (a.yes v)) (path a v o q))
  unfold score acceptProb
  split <;> constructor <;> linarith only [u,w,split]

theorem point_charge (a : Adversary M C Z) (enc : M → Word → C) (dec : C → M)
    (q : ℕ) (s : Draw M C) :
    |realWin a enc dec q (coupled enc dec s) - refWin a enc q s| ≤
      charge enc dec s + 2 * √(q : ℝ) * √(loadAt a enc q s (narrow s)) := by
  by_cases e : charge enc dec s < 1
  · have h := one_draw a enc dec q s
    rw [clean _ _ _ e] at h
    exact h.trans (le_add_of_nonneg_left (charge_pos _ _ _))
  have l := interval a q (observed enc dec (coupled enc dec s))
    (publicOracle (coupled enc dec s)) (coupled enc dec s).bit
  have r := interval a q (visible enc s) (reference enc s) s.bit
  refine le_trans (b:=1) ?_ ((le_of_not_gt e).trans (le_add_of_nonneg_right (by positivity)))
  unfold realWin refWin
  exact abs_le.mpr ⟨by linarith only [l.1,r.2],by linarith only [l.2,r.1]⟩

theorem narrow_mass [Nonempty M] (a : Adversary M C Z) (enc : M → Word → C) (q : ℕ) :
    total a enc q narrow ≤ q * (guess a enc q + mu512) := by
  have h (s : Draw M C) : loadAt a enc q s (narrow s) ≤
      loadAt a enc q s (row s.m) + loadAt a enc q s (privateRow s.z) :=
    union_cost (fun i : Space M C Z => row s.m i.1)
      (fun i => privateRow s.z i.1) (refPath a enc s) q
  have b := avg_mono h
  rw [avg_add] at b
  refine b.trans ?_
  change total a enc q (fun s => row s.m) + total a enc q (fun s => privateRow s.z) ≤ _
  rw [total_eq a enc q (fun s => row s.m),extraction_law,mul_add]
  exact add_le_add le_rfl (rejection_bound a enc q)

theorem additive [Nonempty M] (a : Adversary M C Z) (enc : M → Word → C)
    (dec : C → M) (q : ℕ) :
    advantage a enc dec q ≤ loss enc dec + 2 * q * √(guess a enc q + mu512) := by
  rw [advantage,← joint_law enc dec,← ref_fair a enc q,← avg_sub]
  refine (avg_abs _).trans ((avg_mono (point_charge a enc dec q)).trans ?_)
  rw [avg_add,charge_avg,avg_scale]
  apply add_le_add le_rfl
  have root := (avg_le_root (fun s => loadAt a enc q s (narrow s))
    (fun _ => cost_nonneg _ _ _)).trans (Real.sqrt_le_sqrt (narrow_mass a enc q))
  refine (mul_le_mul_of_nonneg_left root (by positivity : 0 ≤ 2 * √(q : ℝ))).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg q),← mul_assoc,mul_assoc 2,
    Real.mul_self_sqrt (Nat.cast_nonneg q)]

end VCB.QGame.Joint
end

#print axioms VCB.QGame.Joint.exchange_twice
#print axioms VCB.QGame.Joint.charge_avg
#print axioms VCB.QGame.Joint.clean
#print axioms VCB.QGame.Joint.point_charge
#print axioms VCB.QGame.Joint.narrow_mass
#print axioms VCB.QGame.Joint.additive
