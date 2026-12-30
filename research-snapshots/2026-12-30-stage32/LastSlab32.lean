import SlabCalc32
namespace Cubic850.N32.Slabs
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem last_total : total (25:Fin 26) ≤ 71.100 := by
  native_decide
end Cubic850.N32.Slabs
#print axioms Cubic850.N32.Slabs.last_total
