import VCB

/-! Fixed-SHAKE boundary.  The source checks establish the concrete domain
strings and output lengths.  The theorem below isolates the remaining
cryptographic assumption as one explicit fixed-vs-ideal XOF distance.
-/
set_option autoImplicit false
namespace VCB.XOF

def versionDomain : String := "VCB-KEM-1024/v0.5"
def validDomain : String := versionDomain ++ "/KDF"
def rejectDomain : String := versionDomain ++ "/J"
def outputBytes : Nat := 32

theorem domains_distinct : validDomain ≠ rejectDomain := by
  decide

theorem output_contract : outputBytes = 32 := by
  norm_num [outputBytes]

structure FixedBridge where
  ideal : ℝ
  fixed : ℝ
  epsilon : ℝ
  epsilon_nonneg : 0 ≤ epsilon
  distance : |fixed - ideal| ≤ epsilon

theorem fixed_bridge_bound (b : FixedBridge) {center base : ℝ}
    (hbase : |b.ideal - center| ≤ base) :
    |b.fixed - center| ≤ base + b.epsilon := by
  rw [show b.fixed - center = (b.fixed - b.ideal) + (b.ideal - center) by ring]
  calc
    |b.fixed - b.ideal + (b.ideal - center)| ≤
        |b.fixed - b.ideal| + |b.ideal - center| := abs_add_le _ _
    _ ≤ b.epsilon + base := add_le_add b.distance hbase
    _ = base + b.epsilon := add_comm _ _

theorem fixed_bridge_ind_cca {ideal center base : ℝ} (b : FixedBridge)
    (hbase : |ideal - center| ≤ base) (hideal : b.ideal = ideal) :
    |b.fixed - center| ≤ base + b.epsilon := by
  apply fixed_bridge_bound b
  simpa [hideal] using hbase

end VCB.XOF

#print axioms VCB.XOF.domains_distinct
#print axioms VCB.XOF.output_contract
#print axioms VCB.XOF.fixed_bridge_bound
#print axioms VCB.XOF.fixed_bridge_ind_cca
