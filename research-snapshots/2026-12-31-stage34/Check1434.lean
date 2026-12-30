import Fast34
namespace Cubic850.N32.Corners34
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem check14 : ∀ r v : Fin 2,fastTotal (14:Fin 16) (rval 14 r) (tval 14 v) ≤ 71.10405+1.209*(rval 14 r-11.69) := by
  native_decide
end Cubic850.N32.Corners34
