import Energy82

noncomputable section
namespace Stage82
open Cubic850 Real

/-- Normalized upper bound for the sheared family of rows. -/
def upper82 (W H w R D k F : ℝ) : ℝ :=
  let A := √(H^2-1)*R/w
  let C := 0.631*D
  √(W*(W^2-1)*H*D)/12 * (A+2*√((0.521*A)^2+C^2)) +
    W/2*((log F+1.5)/1.098 + 2*log (2*W*k)/(k*1.098))

structure Plan82 (c : ℕ) (w L : ℝ) (W H K : ℕ) (r R D k F : ℝ) : Prop where
  hw : 0 < W
  hw2 : 2 ≤ W
  hh : 0 < H
  hk : 1 ≤ k
  hK : k ≤ (K:ℝ)
  hr : (W:ℝ) ≤ 2*r
  hr' : r ≤ 4/3*(W:ℝ)
  hlo : r*K ≤ (c:ℝ)
  hhi : (c:ℝ) ≤ R*K
  hd : (W:ℝ)/H + (W:ℝ)/k ≤ D
  hf : 1 ≤ F
  hf₁ : ((H:ℝ)-1)*R*L ≤ 4*0.630*F
  hf₂ : w*D*L + ((H:ℝ)-1)*R*L/1.26 ≤ 4*F
  hnodes : (H:ℝ)/w + 0.631*D/r ≤ 1
  hgap : upper82 W H w R D k F < lower82 W r k
def feasible82 (c : ℕ) (w L : ℝ) := ∃ (W H K : ℕ) (r R D k F : ℝ), Plan82 c w L W H K r R D k F
end Stage82
