import VCB

/-! Finite complex amplitudes with the Euclidean norm. Use a separate type so
the sup norm on ordinary functions cannot become the query norm. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace VCB.QGame
open Finset

def Ket (I : Type) := I → ℂ
instance {I : Type} : AddCommGroup (Ket I) := inferInstanceAs (AddCommGroup (I → ℂ))
instance {I : Type} : CoeFun (Ket I) (fun _ => I → ℂ) := ⟨fun a => a⟩

variable {I : Type} [Fintype I]

def mass (x : Ket I) : ℝ := ∑ i, ‖x i‖ ^ 2
theorem pos (x : Ket I) : 0 ≤ mass x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem triangle (x y : Ket I) :
    √(mass (x+y)) ≤ √(mass x) + √(mass y) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (pos _),add_sq,Real.sq_sqrt (pos _),Real.sq_sqrt (pos _)]
  calc
    _ ≤ ∑ i, (‖x i‖ ^ 2 + 2 * (‖x i‖ * ‖y i‖) + ‖y i‖ ^ 2) := by
      apply sum_le_sum
      intro i _
      rw [← mul_assoc,← add_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x i) (y i)) _
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,mul_assoc]
      exact add_le_add_right (add_le_add_left
        (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ
          (fun i => ‖x i‖) (fun i => ‖y i‖)) (by norm_num : (0 : ℝ) ≤ 2)) _) _

instance : NormedAddCommGroup (Ket I) :=
  AddGroupNorm.toNormedAddCommGroup {
    toFun := fun x : Ket I => √(mass x)
    map_zero' := by
      change √(∑ _ : I, ‖(0 : ℂ)‖ ^ 2) = 0
      simp
    neg' := by
      intro x
      change √(∑ i, ‖-(x i)‖ ^ 2) = _
      simp only [norm_neg]; rfl
    add_le' := triangle
    eq_zero_of_map_eq_zero' := by
      intro x h
      have hz := (Real.sqrt_eq_zero (pos x)).mp h
      funext i
      have e := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖x j‖)).mp hz i (mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp e)
  }

theorem norm_mass (x : Ket I) : ‖x‖ ^ 2 = mass x := Real.sq_sqrt (pos x)

def permute (e : I ≃ I) (x : Ket I) : Ket I := fun i => x (e i)
theorem iso (e : I ≃ I) : Isometry (permute e) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  exact congrArg Real.sqrt (e.sum_comp fun i => ‖x i - y i‖ ^ 2)

def project (p : I → Bool) (x : Ket I) : Ket I := fun i => if p i then x i else 0
def other (p : I → Bool) := fun i => !(p i)

theorem split_norm (p : I → Bool) (x : Ket I) :
    ‖project p x‖ ^ 2 + ‖project (other p) x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_mass,norm_mass,norm_mass,mass,mass,mass,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change ‖(if p i then x i else 0)‖ ^ 2 + ‖(if !(p i) then x i else 0)‖ ^ 2 = _
  cases p i <;> simp

theorem project_sub (p : I → Bool) (x y : Ket I) :
    project p x - project p y = project p (x-y) := by
  funext i
  change (if p i then x i else 0) - (if p i then y i else 0) =
    (if p i then x i - y i else 0)
  cases p i <;> simp

def measure (p : I → Bool) (x y : Ket I) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Readout (Ket I) x y (mass (project p x)) (mass (project p y)) where
  yes := project p
  no := project (other p)
  left := by rw [split_norm,hx,one_pow]
  right := by rw [split_norm,hy,one_pow]
  split := by simp only [dist_eq_norm,project_sub,split_norm]
  winLeft := (norm_mass _).symm
  winRight := (norm_mass _).symm

/-- The shared inter-query operation preserves the norm and fixes zero.
This interface also admits purified adaptive control. -/
structure Gate (I : Type) [Fintype I] where
  act : Ket I → Ket I
  isom : Isometry act
  zero : act 0 = 0

def step (g : Gate I) (e : I ≃ I) (x : Ket I) := g.act (permute e x)

theorem step_iso (g : Gate I) (e : I ≃ I) : Isometry (step g e) :=
  g.isom.comp (iso e)

def walk (start : Ket I) (g : ℕ → Gate I) (e : I ≃ I) : ℕ → Ket I
  | 0 => start
  | i+1 => step (g i) e (walk start g e i)

theorem unit_walk (start : Ket I) (hs : ‖start‖ = 1) (g : ℕ → Gate I) (e : I ≃ I)
    (q : ℕ) : ‖walk start g e q‖ = 1 := by
  induction q with
  | zero => exact hs
  | succ q ih =>
    have hz : step (g q) e 0 = 0 := (g q).zero
    rw [walk,← dist_zero_right,← hz,(step_iso _ _).dist_eq,dist_zero_right,ih]

def cost (p : I → Bool) (x : ℕ → Ket I) (q : ℕ) :=
  ∑ i ∈ range q, mass (project p (x i))

theorem localized (a b : I ≃ I) (p : I → Bool)
    (agree : ∀ i, p (a i) = true ∧ p (b i) = true ∨ a i = b i)
    (x : Ket I) : permute a (x - project p x) = permute b (x - project p x) := by
  funext i
  change x (a i) - (if p (a i) then x (a i) else 0) =
    x (b i) - (if p (b i) then x (b i) else 0)
  rcases agree i with h|e
  · rw [h.1,h.2]; simp
  · rw [e]

def trajectory (a b : I ≃ I) (p win : I → Bool)
    (agree : ∀ i, p (a i) = true ∧ p (b i) = true ∨ a i = b i)
    (x : Ket I) (hx : ‖x‖=1) (g : ℕ → Gate I) (q : ℕ) :
    Trajectory (Ket I) q (mass (project win (walk x g a q))) (mass (project win (walk x g b q))) where
  left := walk x g a
  ref := walk x g b
  hit i := project p (walk x g b i)
  U i := step (g i) a
  V i := step (g i) b
  start := rfl
  stepU _ _ := rfl
  stepV _ _ := rfl
  isoU _ _ := step_iso _ _
  isoV _ _ := step_iso _ _
  agree i _ := congrArg (g i).act (localized a b p agree _)
  measure := measure win _ _ (unit_walk _ hx _ _ _) (unit_walk _ hx _ _ _)

theorem game_bound (a b : I ≃ I) (p win : I → Bool)
    (agree : ∀ i, p (a i) = true ∧ p (b i) = true ∨ a i = b i)
    (x : Ket I) (hx : ‖x‖=1) (g : ℕ → Gate I) (q : ℕ) :
    |mass (project win (walk x g a q)) - mass (project win (walk x g b q))| ≤
      2 * √(q : ℝ) * √(cost p (walk x g b) q) := by
  let t := trajectory a b p win agree x hx g q
  have loss := t.measure.probability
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
  exact loss.trans ((hop.travel q le_rfl).trans (mul_le_mul_of_nonneg_left c (by norm_num)))

end VCB.QGame
end

#print axioms VCB.QGame.triangle
#print axioms VCB.QGame.norm_mass
#print axioms VCB.QGame.iso
#print axioms VCB.QGame.split_norm
#print axioms VCB.QGame.unit_walk
#print axioms VCB.QGame.localized
#print axioms VCB.QGame.game_bound
