import QROMOracle

/-! Reference query marginals obtained by measuring a uniform query slot. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024
noncomputable section
namespace VCB.QGame.Joint
open Finset

variable {I S : Type} [Fintype I] [Fintype S]

theorem proj_mass (p : I → Bool) (v : Ket I) :
    mass (project p v) = ∑ i, if p i then ‖v i‖^2 else 0 := by
  refine sum_congr rfl fun i _ => ?_
  change ‖(if p i then v i else 0)‖ ^ 2 = _
  cases p i <;> simp

theorem tags (p : S → I → Bool) (v : Ket I)
    (unique : ∀ i a b, p a i = true → p b i = true → a=b) :
    ∑ a, mass (project (p a) v) ≤ mass v := by
  simp only [proj_mass]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  by_cases hit : ∃ a, p a i = true
  · obtain ⟨a,h⟩ := hit
    rw [sum_eq_single a]
    · rw [if_pos h]
    · intro b _ ne
      exact if_neg (fun t => ne (unique i b a t h))
    · simp
  · push Not at hit
    simp [hit]

theorem tag_cost (p : S → I → Bool) (v : ℕ → Ket I) (q : ℕ)
    (unit : ∀ i, ‖v i‖ = 1)
    (unique : ∀ i a b, p a i = true → p b i = true → a=b) :
    ∑ a, cost (p a) v q ≤ (q : ℝ) := by
  unfold cost
  rw [sum_comm]
  have e (i : ℕ) : ∑ a, mass (project (p a) (v i)) ≤ 1 := by
    apply (tags p _ unique).trans
    rw [← norm_mass,unit,one_pow]
  simpa using sum_le_sum (s:=range q) (fun i _ => e i)

theorem cost_nonneg (p : I → Bool) (v : ℕ → Ket I) (q : ℕ) :
    0 ≤ cost p v q := sum_nonneg fun _ _ => pos _

theorem union_cost (p r : I → Bool) (v : ℕ → Ket I) (q : ℕ) :
    cost (fun i => p i || r i) v q ≤ cost p v q + cost r v q := by
  unfold cost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [proj_mass,proj_mass,proj_mass,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases p i <;> cases r i <;> simp

structure Strategy (C I : Type) [Fintype I] where
  start : View C → Ket I
  unit : ∀ t, ‖start t‖ = 1
  next : View C → ℕ → Gate I
  yes : View C → I → Bool

variable {M C Z : Type} [Fintype M] [Fintype C] [Fintype Z]
  [DecidableEq M] [DecidableEq C]

abbrev Adversary (M C Z : Type) [Fintype M] [Fintype C] [Fintype Z] :=
  Strategy C (Space M C Z)

def path (a : Adversary M C Z) (t : View C) (o : Address M C → Word) :=
  walk (a.start t) (a.next t) (gate o)

def refPath (a : Adversary M C Z) (enc : M → Word → C) (s : Draw M C) :=
  path a (visible enc s) (reference enc s)

omit [DecidableEq M] in
theorem ref_unit (a : Adversary M C Z) (enc : M → Word → C) (s : Draw M C) (i : ℕ) :
    ‖refPath a enc s i‖ = 1 := unit_walk _ (a.unit _) _ _ _

def loadAt (a : Adversary M C Z) (enc : M → Word → C) (q : ℕ)
    (s : Draw M C) (p : Address M C → Bool) :=
  cost (fun i => p i.1) (refPath a enc s) q

def total (a : Adversary M C Z) (enc : M → Word → C) (q : ℕ)
    (p : Draw M C → Address M C → Bool) :=
  avg (fun s => loadAt a enc q s (p s))

def frequency (a : Adversary M C Z) (enc : M → Word → C) (q : ℕ)
    (p : Draw M C → Address M C → Bool) :=
  total a enc q p / q

theorem total_eq (a : Adversary M C Z) (enc : M → Word → C) (q : ℕ)
    (p : Draw M C → Address M C → Bool) :
    total a enc q p = q * frequency a enc q p := by
  by_cases h : q=0
  · subst q; simp [total,avg,loadAt,cost]
  · rw [frequency,mul_div_cancel₀ _ (by exact_mod_cast h : (q : ℝ) ≠ 0)]

theorem freq_nonneg (a : Adversary M C Z) (enc : M → Word → C) (q : ℕ)
    (p : Draw M C → Address M C → Bool) : 0 ≤ frequency a enc q p :=
  div_nonneg (div_nonneg (sum_nonneg fun _ _ => cost_nonneg _ _ _) (by positivity))
    (by positivity)

omit [DecidableEq M] in
theorem private_budget (a : Adversary M C Z) (enc : M → Word → C)
    (q : ℕ) (s : Draw M C) :
    ∑ z, loadAt a enc q s (privateRow z) ≤ (q : ℝ) := by
  apply tag_cost _ _ _ (ref_unit a enc s)
  rintro ⟨x,y,u⟩ l r
  rcases x with x|⟨z,c⟩
  · simp [privateRow]
  · simp [privateRow]; intro hl hr; exact hl.symm.trans hr

theorem rejection_bound [Nonempty M] (a : Adversary M C Z) (enc : M → Word → C)
    (q : ℕ) : total a enc q (fun s => privateRow s.z) ≤ q * mu512 := by
  rw [total,refresh hidden hidden_twice]
  refine avg_bound fun s => ?_
  change (∑ z, loadAt a enc q s (privateRow z)) / (Fintype.card Seed : ℝ) ≤ _
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,mu512,div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (private_budget a enc q s) (by positivity)

def extract (a : Adversary M C Z) (enc : M → Word → C) (q : ℕ) (s : Draw M C) (m : M) :=
  loadAt a enc q s (row m) / q

theorem extract_budget (a : Adversary M C Z) (enc : M → Word → C) (q : ℕ) (s : Draw M C) :
    ∑ m, extract a enc q s m ≤ 1 := by
  unfold extract
  rw [← sum_div]
  by_cases hz : q=0
  · simp [hz]
  rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz : (0:ℝ)<q),one_mul]
  apply tag_cost _ _ _ (ref_unit a enc s)
  rintro ⟨x,y,u⟩ l r
  rcases x with ⟨m,_⟩|x
  · simp [row]; intro hl hr; exact hl.symm.trans hr
  · simp [row]

theorem extraction_law (a : Adversary M C Z) (enc : M → Word → C) (q : ℕ) :
    frequency a enc q (fun s => row s.m) = avg (fun s => extract a enc q s s.m) := by
  unfold frequency total extract avg
  rw [← sum_div,div_right_comm]

end VCB.QGame.Joint
end

#print axioms VCB.QGame.Joint.proj_mass
#print axioms VCB.QGame.Joint.tags
#print axioms VCB.QGame.Joint.tag_cost
#print axioms VCB.QGame.Joint.union_cost
#print axioms VCB.QGame.Joint.total_eq
#print axioms VCB.QGame.Joint.rejection_bound
#print axioms VCB.QGame.Joint.extract_budget
#print axioms VCB.QGame.Joint.extraction_law
