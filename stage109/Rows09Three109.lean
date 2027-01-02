import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block63 : batchThree109 756 12 = true := by decide +kernel
private theorem block64 : batchThree109 768 12 = true := by decide +kernel
private theorem block65 : batchThree109 780 12 = true := by decide +kernel
private theorem block66 : batchThree109 792 12 = true := by decide +kernel
private theorem block67 : batchThree109 804 12 = true := by decide +kernel
private theorem block68 : batchThree109 816 12 = true := by decide +kernel
private theorem block69 : batchThree109 828 12 = true := by decide +kernel

theorem rows09Three109 (k : ℕ) (hl : 63≤k) (hu : k<70) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
end Stage109
