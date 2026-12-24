import VCB

/-! Arithmetic instantiation of the two MLWE hybrid inputs.  The numeric
values are witnesses supplied by an external hardness analysis.  Lean proves
the composition and rejects a witness that misses the 99/2^256 margin.
-/
set_option autoImplicit false
noncomputable section
namespace VCB.MLWE

def alphaWitness : ℝ := 1 / 2^256

theorem alphaWitness_nonneg : 0 ≤ alphaWitness := by
  norm_num [alphaWitness]

theorem joint_gap : 84 * alphaWitness + alphaWitness = 85 / 2^256 := by
  norm_num [alphaWitness]

theorem joint_margin : 84 * alphaWitness + alphaWitness ≤ 99 / 2^256 := by
  norm_num [alphaWitness]

theorem public_margin_numeric {E : Type} [NormedAddCommGroup E]
    {q : Budget} {win : ℝ} (t : PublicReduction512 E q alphaWitness alphaWitness win)
    (hg : q.g ≤ futurePublicQ) (hh : q.h ≤ futurePublicQ)
    (hj : q.j ≤ futurePublicQ) (hd : q.d ≤ futurePublicQ)
    (hrs : q.rs ≤ futurePublicQ) (hx : q.x ≤ futurePublicQ) :
    |win - 1 / 2| < 1 / 2^65 := by
  exact public_margin_10k t hg hh hj hd hrs hx joint_margin

theorem public_adaptive_numeric {E : Type} [NormedAddCommGroup E]
    (s : ResourceSchedule) {n : ℕ} {p r : ℝ}
    (t : PublicReduction512 E s.toBudget alphaWitness alphaWitness r)
    (e : Early n p r) (hw : s.width ≤ 10000) (hd : s.depth ≤ 2^12)
    (hc : s.classical ≤ 2^12) (htotal : s.decaps ≤ 2^12)
    (hn : n ≤ s.decaps) :
    |p - 1 / 2| < 1 / 2^64 := by
  exact public_adaptive_10k_64 s t e hw hd hc htotal hn joint_margin

end VCB.MLWE

#print axioms VCB.MLWE.alphaWitness_nonneg
#print axioms VCB.MLWE.joint_gap
#print axioms VCB.MLWE.joint_margin
#print axioms VCB.MLWE.public_margin_numeric
#print axioms VCB.MLWE.public_adaptive_numeric
