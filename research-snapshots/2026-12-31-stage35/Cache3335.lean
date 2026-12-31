import Cache35
import Adapter3335
namespace Cubic850.N32.Corners33
open Finset
open Cubic850.N35
set_option maxHeartbeats 1500000
def cachedColumn (i : Fin 10) (j : Fin 4) (R T : ℚ) : ℚ :=
  cachedTrap (offsetsI i) (slopesI i) (w0 i j R T) (ws i j) (z0 i j T) (zs i j)
    (dq j/(meshes i)) (meshes i)
theorem cachedColumn_eq (i : Fin 10) (j : Fin 4) (R T : ℚ) :
    cachedColumn i j R T=rapidTrap i j R T := by
  unfold cachedColumn rapidTrap
  rw [cachedTrap_eq]
def cachedTotal (i : Fin 10) (R T : ℚ) : ℚ :=
  10.0304*A R T+3*7.21075*B+fac i+par+77/33400+0.000041+tangent i-offset i+
    (∑ j,(cachedColumn i j R T+errY i j))+7*errT i
theorem cachedTotal_eq (i : Fin 10) (R T : ℚ) : cachedTotal i R T=rapidTotal i R T := by
  unfold cachedTotal rapidTotal
  simp_rw [cachedColumn_eq]
theorem total_cached (i : Fin 10) (r v : Fin 2) :
    total i (rval r) (tval i v) ≤ cachedTotal i (rval r) (tval i v) := by
  rw [cachedTotal_eq]
  exact total_rapid i r v
end Cubic850.N32.Corners33
#print axioms Cubic850.N32.Corners33.total_cached
