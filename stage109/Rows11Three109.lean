import KernelThree109
import Mathlib.Tactic.IntervalCases

/-! Seven groups of twelve values, checked by kernel reduction. -/
namespace Stage109
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem block77 : batchThree109 924 12 = true := by decide +kernel
private theorem block78 : batchThree109 936 12 = true := by decide +kernel
private theorem block79 : batchThree109 948 12 = true := by decide +kernel
private theorem block80 : batchThree109 960 12 = true := by decide +kernel
private theorem block81 : batchThree109 972 12 = true := by decide +kernel
private theorem block82 : batchThree109 984 12 = true := by decide +kernel
private theorem block83 : batchThree109 996 12 = true := by decide +kernel

theorem rows11Three109 (k : ℕ) (hl : 77≤k) (hu : k<84) :
    batchThree109 (12*k) 12 = true := by
  interval_cases k
  · exact block77
  · exact block78
  · exact block79
  · exact block80
  · exact block81
  · exact block82
  · exact block83
end Stage109
