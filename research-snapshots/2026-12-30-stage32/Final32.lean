import Cierre32
import LastSlab32
import TurboCheck032
import TurboCheck132
import TurboCheck232
import TurboCheck332
import TurboCheck432
namespace Cubic850.N32.Slabs
set_option maxHeartbeats 1500000
theorem all_total : ∀ i : Fin 26,total i ≤ 71.100 := by
  intro i
  fin_cases i
  · rw [←turboTotal_eq]; exact batch0 0
  · rw [←turboTotal_eq]; exact batch0 1
  · rw [←turboTotal_eq]; exact batch0 2
  · rw [←turboTotal_eq]; exact batch0 3
  · rw [←turboTotal_eq]; exact batch0 4
  · rw [←turboTotal_eq]; exact batch1 0
  · rw [←turboTotal_eq]; exact batch1 1
  · rw [←turboTotal_eq]; exact batch1 2
  · rw [←turboTotal_eq]; exact batch1 3
  · rw [←turboTotal_eq]; exact batch1 4
  · rw [←turboTotal_eq]; exact batch2 0
  · rw [←turboTotal_eq]; exact batch2 1
  · rw [←turboTotal_eq]; exact batch2 2
  · rw [←turboTotal_eq]; exact batch2 3
  · rw [←turboTotal_eq]; exact batch2 4
  · rw [←turboTotal_eq]; exact batch3 0
  · rw [←turboTotal_eq]; exact batch3 1
  · rw [←turboTotal_eq]; exact batch3 2
  · rw [←turboTotal_eq]; exact batch3 3
  · rw [←turboTotal_eq]; exact batch3 4
  · rw [←turboTotal_eq]; exact batch4 0
  · rw [←turboTotal_eq]; exact batch4 1
  · rw [←turboTotal_eq]; exact batch4 2
  · rw [←turboTotal_eq]; exact batch4 3
  · rw [←turboTotal_eq]; exact batch4 4
  · exact last_total

theorem exclusionHigh15 {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 15) :
    t < 22*(c/1169) := exclusionHigh15_from_checks all_total sol

end Cubic850.N32.Slabs
#print axioms Cubic850.N32.Slabs.all_total
#print axioms Cubic850.N32.Slabs.exclusionHigh15
