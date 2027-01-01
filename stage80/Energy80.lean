import Weights80
import Bounds80
namespace Stage80
open Cubic850 Cubic850.N21 Finset Real

/-- Each column index occurs at most once. The offset 3 covers both
    integer divisions and the midpoint shift of the linear majorant. -/
theorem budget80 (G : ℕ) (y : ℝ) :
    ∑ i : Fin G, max (y-3-((i.val+i.val/3+i.val/9:ℕ):ℝ)) 0 ≤ y^2/(2*(13/9)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => max (y-3-((i+i/3+i/9:ℕ):ℝ)) 0)]
  apply le_trans _ (N20.cap G y (13/9) (by norm_num))
  apply sum_le_sum
  intro i _
  apply max_le_max _ le_rfl
  have H : 13*(i:ℝ) ≤ 9*((i+i/3+i/9:ℕ):ℝ)+14 := by
    exact_mod_cast (show 13*i ≤ 9*(i+i/3+i/9)+14 by omega)
  linarith only [H]

/-- At threshold rK-3 the error columns of weight c have zero deficit.
    We retain the exact total row cost of the new scaling. -/
theorem energy80 {G W K c : ℕ} {r k : ℝ} (hn : r*K ≤ (c:ℝ))
    (hk : 1 ≤ k) (hK : k ≤ (K:ℝ))
    {f : Fin (W*K) → Idx G (W*K)} (hi : Function.Injective f) :
    lower80 W r k * (K:ℝ)^2 + (3/2)*(W:ℝ)*K*((K:ℝ)-1) ≤
      ((∑ j, wt80 c (f j):ℕ):ℝ) := by
  let y := r*(K:ℝ)
  have hh : y-3 ≤ (c:ℝ) := by unfold y; linarith only [hn]
  apply le_trans _ (N20.dual hi (wt80 c) (y-3))
  simp only [Fintype.sum_sum_type,wt80,max_eq_right (sub_nonpos.mpr hh),sum_const_zero,add_zero]
  have H := budget80 G y
  have hk' : 0 < k := by linarith
  have hk'' : (W:ℝ)*K ≤ (W:ℝ)*K^2/k := by
    rw [le_div_iff₀ hk']
    nlinarith only [mul_le_mul_of_nonneg_left hK (show 0 ≤ (W:ℝ)*K by positivity)]
  unfold lower80
  dsimp only [y] at H ⊢
  simp only [Nat.cast_mul,div_eq_mul_inv] at hk'' ⊢ H
  linarith only [H,hk'',show 0 ≤ (W:ℝ)*K by positivity]

end Stage80
#print axioms Stage80.budget80
#print axioms Stage80.energy80
