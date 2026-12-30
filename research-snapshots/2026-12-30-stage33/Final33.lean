import Cierre33
import FastCheck033
import FastCheck133
import FastCheck233
import FastCheck333
import FastCheck433
import FastCheck533
import FastCheck633
import FastCheck733
import FastCheck833
import FastCheck933
namespace Cubic850.N32.Corners33
set_option maxHeartbeats 1500000
theorem all_total : ∀ i : Fin 10, ∀ r v : Fin 2, total i (rval r) (tval i v) ≤
    71.1039+1.209*(rval r-11.69) := by
  intro i r v
  fin_cases i
  · exact check0' r v
  · exact check1' r v
  · exact check2' r v
  · exact check3' r v
  · exact check4' r v
  · exact check5' r v
  · exact check6' r v
  · exact check7' r v
  · exact check8' r v
  · exact check9' r v
/-- The arithmetic and analytic proof, together with all ten exact
four-corner certificates, excludes T≥0.03 in the descending u=15 case. -/
theorem exclusionLow15 {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 15) :
    t < 3*(c/1169) := exclusionLow15_from_checks all_total sol
end Cubic850.N32.Corners33
#print axioms Cubic850.N32.Corners33.all_total
#print axioms Cubic850.N32.Corners33.exclusionLow15
