import Adapter3435
namespace Cubic850.N32.Corners34
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem rapidCheck08 : ∀ r v : Fin 2, rapidTotal (8:Fin 16) (rval 8 r) (tval 8 v) ≤ 71.10405+1.209*((rval 8 r)-11.69) := by
  native_decide
end Cubic850.N32.Corners34
#print axioms Cubic850.N32.Corners34.rapidCheck08
