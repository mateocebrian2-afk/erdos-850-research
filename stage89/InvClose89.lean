import InvBase89
import Close86
import InvPlane89
import InvLine89

namespace Stage89
/- The determinant contradiction for the inverse branch. -/
open Real Stage85 Stage86
set_option maxHeartbeats 2300000

/-- The gap threshold here is polynomial in the logarithmic height of d.
    The integer and analytic parts of the determinant still contradict one another. -/
theorem noNarrow89 {p d M E T : ℕ} (H : Narrow89 p d M E T) : False := by
  obtain ⟨B⟩ := invBases89 H (invForcedShort89 H)
  obtain ⟨_,_,F,⟨G⟩⟩ := invBuildLine89 H rfl B
  exact incompatible85 H.hp F G

end Stage89
#print axioms Stage89.noNarrow89
