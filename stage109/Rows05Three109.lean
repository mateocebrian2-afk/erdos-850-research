import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block35 : batchThree109 420 12 = true := by decide +kernel
private theorem block36 : batchThree109 432 12 = true := by decide +kernel
private theorem block37 : batchThree109 444 12 = true := by decide +kernel
private theorem block38 : batchThree109 456 12 = true := by decide +kernel
private theorem block39 : batchThree109 468 12 = true := by decide +kernel
private theorem block40 : batchThree109 480 12 = true := by decide +kernel
private theorem block41 : batchThree109 492 12 = true := by decide +kernel

theorem rows05Three109 (k : ℕ) (hl : 35≤k) (hu : k<42) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
end Stage109
