import Bounds21

noncomputable section
namespace Stage80
open Cubic850 Real

/-- Strengthened normalized lower energy for the ternary determinant. -/
def lower80 (W r k : ℝ) : ℝ :=
  W*r - (9/26)*r^2 - (3/2)*W - 2*W/k

structure Plan80 (c : ℕ) (w L : ℝ) (W H K : ℕ) (r R D k F : ℝ) : Prop where
  hw : 0 < W
  hw2 : 2 ≤ W
  hh : 0 < H
  hk : 1 ≤ k
  hK : k ≤ (K:ℝ)
  hr : (W:ℝ) ≤ r
  hr' : r ≤ 4/3*(W:ℝ)
  hlo : r*K ≤ (c:ℝ)
  hhi : (c:ℝ) ≤ R*K
  hd : (W:ℝ)/H + (W:ℝ)/k ≤ D
  hf : 1 ≤ F
  hf₁ : ((H:ℝ)-1)*R*L ≤ 4*0.630*F
  hf₂ : w*D*L ≤ 4*F
  hnodes : (H:ℝ)/w + 0.631*D/r ≤ 1
  hgap : upper21 W H w R D k F < lower80 W r k
def feasible80 (c : ℕ) (w L : ℝ) := ∃ (W H K : ℕ) (r R D k F : ℝ), Plan80 c w L W H K r R D k F
end Stage80
