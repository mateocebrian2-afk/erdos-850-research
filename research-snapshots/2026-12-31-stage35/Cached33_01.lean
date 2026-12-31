import Cache3335
namespace Cubic850.N32.Corners33
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem cachedCheck01 : ∀ r v : Fin 2, cachedTotal (1:Fin 10) (rval r) (tval 1 v) ≤ 71.1039+1.209*((rval r)-11.69) := by
  native_decide
end Cubic850.N32.Corners33
#print axioms Cubic850.N32.Corners33.cachedCheck01
