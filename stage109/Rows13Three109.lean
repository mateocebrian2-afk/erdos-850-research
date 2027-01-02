import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block91 : batchThree109 1092 12 = true := by decide +kernel
private theorem block92 : batchThree109 1104 12 = true := by decide +kernel
private theorem block93 : batchThree109 1116 12 = true := by decide +kernel
private theorem block94 : batchThree109 1128 12 = true := by decide +kernel
private theorem block95 : batchThree109 1140 12 = true := by decide +kernel
private theorem block96 : batchThree109 1152 12 = true := by decide +kernel
private theorem block97 : batchThree109 1164 12 = true := by decide +kernel

theorem rows13Three109 (k : ℕ) (hl : 91≤k) (hu : k<98) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block91
  · exact block92
  · exact block93
  · exact block94
  · exact block95
  · exact block96
  · exact block97
end Stage109
