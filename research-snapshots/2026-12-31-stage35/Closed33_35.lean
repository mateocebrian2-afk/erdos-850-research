import Cierre33
import Cache3335
import Cached33_00
import Cached33_01
import Cached33_02
import Cached33_03
import Cached33_04
import Cached33_05
import Cached33_06
import Cached33_07
import Cached33_08
import Cached33_09
namespace Cubic850.N32.Corners33
set_option maxHeartbeats 1500000
theorem all_mid_total35 : ∀ i : Fin 10, ∀ r v : Fin 2, total i (rval r) (tval i v) ≤
    71.1039+1.209*(rval r-11.69) := by
  intro i r v
  fin_cases i
  · exact (total_cached 0 r v).trans (cachedCheck00 r v)
  · exact (total_cached 1 r v).trans (cachedCheck01 r v)
  · exact (total_cached 2 r v).trans (cachedCheck02 r v)
  · exact (total_cached 3 r v).trans (cachedCheck03 r v)
  · exact (total_cached 4 r v).trans (cachedCheck04 r v)
  · exact (total_cached 5 r v).trans (cachedCheck05 r v)
  · exact (total_cached 6 r v).trans (cachedCheck06 r v)
  · exact (total_cached 7 r v).trans (cachedCheck07 r v)
  · exact (total_cached 8 r v).trans (cachedCheck08 r v)
  · exact (total_cached 9 r v).trans (cachedCheck09 r v)
theorem exclusionMid15 {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 15) : t < 3*(c/1169) :=
  exclusionLow15_from_checks all_mid_total35 sol
end Cubic850.N32.Corners33
#print axioms Cubic850.N32.Corners33.exclusionMid15
