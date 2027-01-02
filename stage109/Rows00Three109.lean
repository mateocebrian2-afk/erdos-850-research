import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block0 : batchThree109 0 12 = true := by decide +kernel
private theorem block1 : batchThree109 12 12 = true := by decide +kernel
private theorem block2 : batchThree109 24 12 = true := by decide +kernel
private theorem block3 : batchThree109 36 12 = true := by decide +kernel
private theorem block4 : batchThree109 48 12 = true := by decide +kernel
private theorem block5 : batchThree109 60 12 = true := by decide +kernel
private theorem block6 : batchThree109 72 12 = true := by decide +kernel

theorem rows00Three109 (k : ℕ) (hl : 0≤k) (hu : k<7) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
end Stage109
