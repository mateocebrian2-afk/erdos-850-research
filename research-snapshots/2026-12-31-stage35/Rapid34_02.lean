import Adapter3435
namespace Cubic850.N32.Corners34
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem rapidCheck02 : ∀ r v : Fin 2, rapidTotal (2:Fin 16) (rval 2 r) (tval 2 v) ≤ 71.10405+1.209*((rval 2 r)-11.69) := by
  native_decide
end Cubic850.N32.Corners34
#print axioms Cubic850.N32.Corners34.rapidCheck02
