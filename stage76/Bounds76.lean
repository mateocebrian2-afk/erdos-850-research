import Bounds21

noncomputable section
namespace Stage76
open Cubic850 Real

/-- Strengthened normalized lower energy for the ternary determinant. -/
def lower76 (W _r k : ℝ) : ℝ :=
  (5/8)*W^2-W-W/k

structure Plan76 (c : ℕ) (w L : ℝ) (W H K : ℕ) (r R D k F : ℝ) : Prop where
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
  hgap : upper21 W H w R D k F < lower76 W r k
def feasible76 (c : ℕ) (w L : ℝ) := ∃ (W H K : ℕ) (r R D k F : ℝ), Plan76 c w L W H K r R D k F
end Stage76
