import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block84 : batchThree109 1008 12 = true := by decide +kernel
private theorem block85 : batchThree109 1020 12 = true := by decide +kernel
private theorem block86 : batchThree109 1032 12 = true := by decide +kernel
private theorem block87 : batchThree109 1044 12 = true := by decide +kernel
private theorem block88 : batchThree109 1056 12 = true := by decide +kernel
private theorem block89 : batchThree109 1068 12 = true := by decide +kernel
private theorem block90 : batchThree109 1080 12 = true := by decide +kernel

theorem rows12Three109 (k : ℕ) (hl : 84≤k) (hu : k<91) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block84
  · exact block85
  · exact block86
  · exact block87
  · exact block88
  · exact block89
  · exact block90
end Stage109
