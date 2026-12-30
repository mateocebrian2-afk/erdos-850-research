import Calc34
namespace Cubic850.N32.Corners34
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem valid_params : ∀ i,Params i := by
  unfold Params
  native_decide
end Cubic850.N32.Corners34
#print axioms Cubic850.N32.Corners34.valid_params
