import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block14 : batchThree109 168 12 = true := by decide +kernel
private theorem block15 : batchThree109 180 12 = true := by decide +kernel
private theorem block16 : batchThree109 192 12 = true := by decide +kernel
private theorem block17 : batchThree109 204 12 = true := by decide +kernel
private theorem block18 : batchThree109 216 12 = true := by decide +kernel
private theorem block19 : batchThree109 228 12 = true := by decide +kernel
private theorem block20 : batchThree109 240 12 = true := by decide +kernel

theorem rows02Three109 (k : ℕ) (hl : 14≤k) (hu : k<21) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
end Stage109
