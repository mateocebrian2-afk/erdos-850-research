import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block49 : batchThree109 588 12 = true := by decide +kernel
private theorem block50 : batchThree109 600 12 = true := by decide +kernel
private theorem block51 : batchThree109 612 12 = true := by decide +kernel
private theorem block52 : batchThree109 624 12 = true := by decide +kernel
private theorem block53 : batchThree109 636 12 = true := by decide +kernel
private theorem block54 : batchThree109 648 12 = true := by decide +kernel
private theorem block55 : batchThree109 660 12 = true := by decide +kernel

theorem rows07Three109 (k : ℕ) (hl : 49≤k) (hu : k<56) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
end Stage109
