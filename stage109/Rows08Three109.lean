import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block56 : batchThree109 672 12 = true := by decide +kernel
private theorem block57 : batchThree109 684 12 = true := by decide +kernel
private theorem block58 : batchThree109 696 12 = true := by decide +kernel
private theorem block59 : batchThree109 708 12 = true := by decide +kernel
private theorem block60 : batchThree109 720 12 = true := by decide +kernel
private theorem block61 : batchThree109 732 12 = true := by decide +kernel
private theorem block62 : batchThree109 744 12 = true := by decide +kernel

theorem rows08Three109 (k : ℕ) (hl : 56≤k) (hu : k<63) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
end Stage109
