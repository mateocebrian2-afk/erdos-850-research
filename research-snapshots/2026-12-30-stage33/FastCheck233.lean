import Fast33
namespace Cubic850.N32.Corners33
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem fastcheck2 : ∀ r v : Fin 2,fastTotal (2:Fin 10) (rval r) (tval 2 v) ≤
    71.1039+1.209*(rval r-11.69) := by
  native_decide
theorem check2' (r v : Fin 2) : total (2:Fin 10) (rval r) (tval 2 v) ≤
    71.1039+1.209*(rval r-11.69) := by
  rw [←turboTotal_eq]
  exact (turboTotal_le _ _ _).trans (fastcheck2 r v)
end Cubic850.N32.Corners33
#print axioms Cubic850.N32.Corners33.check2'
