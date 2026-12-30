import Turbo32
namespace Cubic850.N32.Slabs
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem batch2 : ∀ j : Fin 5, turboTotal (⟨j.val+10,by omega⟩ : Fin 26) ≤ 71.100 := by
  native_decide
end Cubic850.N32.Slabs
#print axioms Cubic850.N32.Slabs.batch2
