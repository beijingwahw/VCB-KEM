import QROMGame
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
noncomputable section
namespace VCB.QGame.Joint
open Finset

variable {Ω : Type} [Fintype Ω]

def avg (f : Ω → ℝ) : ℝ := (∑ s, f s) / Fintype.card Ω

theorem avg_perm (e : Ω ≃ Ω) (f : Ω → ℝ) : avg (fun s => f (e s)) = avg f := by
  rw [avg,avg,Equiv.sum_comp]

theorem avg_flip (e : Ω → Ω) (h : Function.Involutive e) (f : Ω → ℝ) :
    avg (fun s => f (e s)) = avg f :=
  avg_perm ⟨e,e,h,h⟩ f

theorem avg_mono {f g : Ω → ℝ} (h : ∀ s, f s ≤ g s) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun s _ => h s) (by positivity)

theorem avg_add (f g : Ω → ℝ) : avg (fun s => f s + g s) = avg f + avg g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_sub (f g : Ω → ℝ) : avg (fun s => f s - g s) = avg f - avg g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem avg_scale (a : ℝ) (f : Ω → ℝ) : avg (fun s => a * f s) = a * avg f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_abs (f : Ω → ℝ) : |avg f| ≤ avg (fun s => |f s|) := by
  rw [avg,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card Ω) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

theorem avg_le_root (f : Ω → ℝ) (h : ∀ s, 0 ≤ f s) :
    avg (fun s => √(f s)) ≤ √(avg f) := by
  have a := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Ω => 1) (fun s => √(f s))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,
    Real.sq_sqrt (h _)] at a
  unfold avg
  rw [Real.sqrt_div (sum_nonneg (fun s _ => h s))]
  by_cases hz : (Fintype.card Ω : ℝ) = 0
  · rw [hz,Real.sqrt_zero,div_zero,div_zero]
  have p := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hz)
  rw [div_le_div_iff₀ p (Real.sqrt_pos.mpr p)]
  refine (mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_comm (√(Fintype.card Ω : ℝ)),mul_assoc,Real.mul_self_sqrt (by positivity)]

theorem avg_const [Nonempty Ω] (x : ℝ) : avg (fun _ : Ω => x) = x := by
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem avg_bound [Nonempty Ω] {f : Ω → ℝ} {k : ℝ} (h : ∀ s, f s ≤ k) : avg f ≤ k :=
  (avg_mono (g := fun _ => k) h).trans_eq (avg_const _)

theorem avg_comm {S : Type} [Fintype S] (f : Ω → S → ℝ) :
    avg (fun s => avg (f s)) = avg (fun t => avg (fun s => f s t)) := by
  unfold avg
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]

theorem avg_joint {S : Type} [Fintype S] (f : Ω → S → ℝ) :
    avg (fun s => avg (f s)) = avg (fun p : Ω × S => f p.1 p.2) := by
  unfold avg
  rw [← sum_div,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_div,
    mul_comm]

theorem fair [Nonempty Ω] (f : Ω → ℝ) (e : Ω → Ω) (he : Function.Involutive e)
    (hf : ∀ s, f (e s) + f s = 1) : avg f = 1/2 := by
  have h : avg (fun s => f (e s) + f s) = 1 := by simp only [hf, avg_const]
  rw [avg_add,avg_flip e he] at h
  linarith


/-- Replace a uniform hidden coordinate by a fresh external draw when the
joint exchange map is involutive. No independence hypothesis on f. -/
theorem refresh {S : Type} [Fintype S] [Nonempty S] (swap : Ω × S → Ω × S)
    (h : Function.Involutive swap) (f : Ω → ℝ) :
    avg f = avg (fun s => avg (fun t => f (swap (s,t)).1)) := by
  rw [avg_joint]
  have eq := avg_flip swap h (fun p => f p.1)
  rw [eq,← avg_joint (fun s (_ : S) => f s)]
  simp only [avg_const]

theorem avg_gap (f g w : Ω → ℝ) (k : ℝ) (hk : 0 ≤ k) (hw : ∀ s, 0 ≤ w s)
    (h : ∀ s, |f s - g s| ≤ k * √(w s)) :
    |avg f - avg g| ≤ k * √(avg w) := by
  rw [← avg_sub]
  refine (avg_abs _).trans ((avg_mono h).trans ?_)
  rw [avg_scale]
  exact mul_le_mul_of_nonneg_left (avg_le_root w hw) hk

end VCB.QGame.Joint
end

#print axioms VCB.QGame.Joint.avg_perm
#print axioms VCB.QGame.Joint.avg_le_root
#print axioms VCB.QGame.Joint.avg_joint
#print axioms VCB.QGame.Joint.refresh
#print axioms VCB.QGame.Joint.avg_gap
#print axioms VCB.QGame.Joint.fair
