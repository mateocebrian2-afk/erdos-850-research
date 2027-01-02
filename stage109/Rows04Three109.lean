import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block28 : batchThree109 336 12 = true := by decide +kernel
private theorem block29 : batchThree109 348 12 = true := by decide +kernel
private theorem block30 : batchThree109 360 12 = true := by decide +kernel
private theorem block31 : batchThree109 372 12 = true := by decide +kernel
private theorem block32 : batchThree109 384 12 = true := by decide +kernel
private theorem block33 : batchThree109 396 12 = true := by decide +kernel
private theorem block34 : batchThree109 408 12 = true := by decide +kernel

theorem rows04Three109 (k : ℕ) (hl : 28≤k) (hu : k<35) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
end Stage109
