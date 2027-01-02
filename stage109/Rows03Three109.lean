import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block21 : batchThree109 252 12 = true := by decide +kernel
private theorem block22 : batchThree109 264 12 = true := by decide +kernel
private theorem block23 : batchThree109 276 12 = true := by decide +kernel
private theorem block24 : batchThree109 288 12 = true := by decide +kernel
private theorem block25 : batchThree109 300 12 = true := by decide +kernel
private theorem block26 : batchThree109 312 12 = true := by decide +kernel
private theorem block27 : batchThree109 324 12 = true := by decide +kernel

theorem rows03Three109 (k : ℕ) (hl : 21≤k) (hu : k<28) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
end Stage109
