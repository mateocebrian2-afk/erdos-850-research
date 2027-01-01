import Grid92

namespace Stage92

/-- 4 ≤ a ≤ 38565. The case a = 3 is handled by a separate argument. -/
theorem table92 : grid92 4 38562 = true := by native_decide

end Stage92
#print axioms Stage92.table92
