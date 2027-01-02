import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block70 : batchThree109 840 12 = true := by decide +kernel
private theorem block71 : batchThree109 852 12 = true := by decide +kernel
private theorem block72 : batchThree109 864 12 = true := by decide +kernel
private theorem block73 : batchThree109 876 12 = true := by decide +kernel
private theorem block74 : batchThree109 888 12 = true := by decide +kernel
private theorem block75 : batchThree109 900 12 = true := by decide +kernel
private theorem block76 : batchThree109 912 12 = true := by decide +kernel

theorem rows10Three109 (k : ℕ) (hl : 70≤k) (hu : k<77) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75
  · exact block76
end Stage109
