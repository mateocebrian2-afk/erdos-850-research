import Cierre34
import CheckParams34
import CheckCorners34
import Adapter3335
import Adapter3435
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
import Cache3335
import Rapid34_01
import Rapid34_02
import Rapid34_03
import Rapid34_04
import Rapid34_05
import Rapid34_06
import Rapid34_08
import Rapid34_09
import Check0034
import Check0734
import Check1034
import Check1134
import Check1234
import Check1334
import Check1434
import Check1534
namespace Cubic850.N32.Corners33
set_option maxHeartbeats 1500000
theorem all_total35 : ∀ i : Fin 10, ∀ r v : Fin 2, total i (rval r) (tval i v) ≤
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
end Cubic850.N32.Corners33
namespace Cubic850.N32.Corners34
set_option maxHeartbeats 1500000
theorem all_total35 : ∀ i : Fin 16, ∀ r v : Fin 2, total i (rval i r) (tval i v) ≤
    71.10405+1.209*(rval i r-11.69) := by
  intro i r v
  fin_cases i
  · exact (total_le 0 (rval 0 r) (tval 0 v)).trans (check00 r v)
  · exact (total_rapid 1 r v).trans (rapidCheck01 r v)
  · exact (total_rapid 2 r v).trans (rapidCheck02 r v)
  · exact (total_rapid 3 r v).trans (rapidCheck03 r v)
  · exact (total_rapid 4 r v).trans (rapidCheck04 r v)
  · exact (total_rapid 5 r v).trans (rapidCheck05 r v)
  · exact (total_rapid 6 r v).trans (rapidCheck06 r v)
  · exact (total_le 7 (rval 7 r) (tval 7 v)).trans (check07 r v)
  · exact (total_rapid 8 r v).trans (rapidCheck08 r v)
  · exact (total_rapid 9 r v).trans (rapidCheck09 r v)
  · exact (total_le 10 (rval 10 r) (tval 10 v)).trans (check10 r v)
  · exact (total_le 11 (rval 11 r) (tval 11 v)).trans (check11 r v)
  · exact (total_le 12 (rval 12 r) (tval 12 v)).trans (check12 r v)
  · exact (total_le 13 (rval 13 r) (tval 13 v)).trans (check13 r v)
  · exact (total_le 14 (rval 14 r) (tval 14 v)).trans (check14 r v)
  · exact (total_le 15 (rval 15 r) (tval 15 v)).trans (check15 r v)
end Cubic850.N32.Corners34
namespace Cubic850.N35
/-- Unconditional exclusion of the descending u=15 hypothesis, using only
the original arithmetic predicate and checked finite certificate families.
This theorem is specific to the descending u=15 branch, not the entire
Erdos problem 850. -/
theorem exclusion15 {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 15) : False :=
  N32.Corners34.exclusion15_from_checks N32.Corners33.all_total35
    N32.Corners34.valid_params N32.Corners34.all_total35 sol
end Cubic850.N35
#print axioms Cubic850.N32.Corners33.all_total35
#print axioms Cubic850.N32.Corners34.all_total35
#print axioms Cubic850.N35.exclusion15
