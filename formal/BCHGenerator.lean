import BCHLocator
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace VCB.BCH.Radius
open Finset

set_option maxHeartbeats 8000000 in
theorem generator_zeros : ∀ k : Fin 32,
    horner (k.val+1) 0 ((List.range 125).map generator) = 0 := by decide +kernel

end VCB.BCH.Radius

#print axioms VCB.BCH.Radius.generator_zeros
