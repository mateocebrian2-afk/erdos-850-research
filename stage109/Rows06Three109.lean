import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block42 : batchThree109 504 12 = true := by decide +kernel
private theorem block43 : batchThree109 516 12 = true := by decide +kernel
private theorem block44 : batchThree109 528 12 = true := by decide +kernel
private theorem block45 : batchThree109 540 12 = true := by decide +kernel
private theorem block46 : batchThree109 552 12 = true := by decide +kernel
private theorem block47 : batchThree109 564 12 = true := by decide +kernel
private theorem block48 : batchThree109 576 12 = true := by decide +kernel

theorem rows06Three109 (k : ℕ) (hl : 42≤k) (hu : k<49) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
end Stage109
