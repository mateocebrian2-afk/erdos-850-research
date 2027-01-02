import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block7 : batchThree109 84 12 = true := by decide +kernel
private theorem block8 : batchThree109 96 12 = true := by decide +kernel
private theorem block9 : batchThree109 108 12 = true := by decide +kernel
private theorem block10 : batchThree109 120 12 = true := by decide +kernel
private theorem block11 : batchThree109 132 12 = true := by decide +kernel
private theorem block12 : batchThree109 144 12 = true := by decide +kernel
private theorem block13 : batchThree109 156 12 = true := by decide +kernel

theorem rows01Three109 (k : ℕ) (hl : 7≤k) (hu : k<14) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
end Stage109
