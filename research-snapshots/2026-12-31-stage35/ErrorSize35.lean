import Adapter3335
import Adapter3435
namespace Cubic850.N35
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem error33_small : ∀ i : Fin 10, err (N32.Corners33.slopesI i) < (1:ℚ)/10^29 := by native_decide
theorem error34_small : ∀ i : Fin 16, err (N32.Corners34.slopesI i) < (9:ℚ)/10^17 := by native_decide
end Cubic850.N35
#print axioms Cubic850.N35.error33_small
#print axioms Cubic850.N35.error34_small
