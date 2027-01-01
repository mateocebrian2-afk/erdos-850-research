import Pick86
import BuildPlane86

namespace Stage86
open Stage85 Real
set_option maxHeartbeats 1800000

/-- Construction85 when the short relation does not exist. -/
theorem long86 {p d M E T : ℕ} (H : Narrow85 p d M E T)
    (hn : ¬Short86 M E T ⌈log d⌉₊) :
    ∃ (n J : ℕ) (F : Interpolation85 n J), Nonempty (Layers85 p F.C) := by
  let h := ⌈log d⌉₊
  let K := ⌈200000000*(h:ℝ)^5*log p⌉₊
  let I := ⌈(K:ℝ)/(300*h)⌉₊
  let V := 100000*h^2
  let W := 4*h^2
  have P : Params86 p d M E T h K I V W := params86 H rfl rfl rfl rfl rfl
  choose r s v hr hs hlo hhi hb using pick86 H P rfl rfl hn
  exact buildPlane86 H rfl rfl rfl rfl P r s v hr hs hlo hhi hb

theorem forcedShort86 {p d M E T : ℕ} (H : Narrow85 p d M E T) :
    Short86 M E T ⌈log d⌉₊ := by
  by_contra hn
  obtain ⟨_,_,F,⟨G⟩⟩ := long86 H hn
  exact incompatible85 H.hp F G

end Stage86
#print axioms Stage86.long86
#print axioms Stage86.forcedShort86
