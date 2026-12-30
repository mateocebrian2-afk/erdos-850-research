import Cierre34
import CheckParams34
import Final33
import CheckCorners34
import Check0034
import Check0134
import Check0234
import Check0334
import Check0434
import Check0534
import Check0634
import Check0734
import Check0834
import Check0934
import Check1034
import Check1134
import Check1234
import Check1334
import Check1434
import Check1534
namespace Cubic850.N32.Corners34
set_option maxHeartbeats 1500000
theorem all_fast : ∀ i : Fin 16, ∀ r v : Fin 2, fastTotal i (rval i r) (tval i v) ≤ 71.10405+1.209*(rval i r-11.69) := by
  intro i r v
  fin_cases i
  · exact check00 r v
  · exact check01 r v
  · exact check02 r v
  · exact check03 r v
  · exact check04 r v
  · exact check05 r v
  · exact check06 r v
  · exact check07 r v
  · exact check08 r v
  · exact check09 r v
  · exact check10 r v
  · exact check11 r v
  · exact check12 r v
  · exact check13 r v
  · exact check14 r v
  · exact check15 r v
theorem all_total : ∀ i : Fin 16, ∀ r v : Fin 2, total i (rval i r) (tval i v) ≤ 71.10405+1.209*(rval i r-11.69) := fun i r v => fastcheck i r v all_fast
/-- Descending u=15; this file is the pending assembly until all native checks finish. -/
theorem exclusion15 {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 15) : False :=
  exclusion15_from_checks Corners33.all_total valid_params all_total sol
end Cubic850.N32.Corners34
#print axioms Cubic850.N32.Corners34.exclusion15
