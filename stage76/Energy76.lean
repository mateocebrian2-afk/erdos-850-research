import Weights76
import Bounds76
namespace Stage76
open Cubic850 Cubic850.N21 Finset Real

/-- Only one Newton column per index is available. The midpoint
    correction absorbs rounding down to an integer weight. -/
theorem budget76 (G : ℕ) (y : ℝ) :
    ∑ i : Fin G, max (y-2-((i.val+i.val/3:ℕ):ℝ)) 0 ≤ y^2/(2*(4/3)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => max (y-2-((i+i/3:ℕ):ℝ)) 0)]
  apply le_trans _ (N20.cap G y (4/3) (by norm_num))
  apply sum_le_sum
  intro i _
  apply max_le_max _ le_rfl
  have H : 4*(i:ℝ) ≤ 3*((i+i/3:ℕ):ℝ)+2 := by
    exact_mod_cast (show 4*i ≤ 3*(i+i/3)+2 by omega)
  linarith only [H]

theorem energy76 {G W K c : ℕ} {r k : ℝ} (hn : W*K ≤ c)
    (hk : 1 ≤ k) (hK : k ≤ (K:ℝ))
    {f : Fin (W*K) → Idx G (W*K)} (hi : Function.Injective f) :
    lower76 W r k * (K:ℝ)^2 + (W:ℝ)*K*((K:ℝ)-1) ≤
      ((∑ j, wt76 c (f j):ℕ):ℝ) := by
  let y := (↑(W*K:ℕ):ℝ)
  have hh : y-2 ≤ (c:ℝ) := by
    unfold y
    linarith only [show (↑(W*K:ℕ):ℝ) ≤ c by exact_mod_cast hn]
  apply le_trans _ (N20.dual hi (wt76 c) (y-2))
  simp only [Fintype.sum_sum_type,wt76,max_eq_right (sub_nonpos.mpr hh),sum_const_zero,add_zero]
  have H := budget76 G y
  have hk' : 0 < k := by linarith
  have hk'' : (W:ℝ)*K ≤ (W:ℝ)*K^2/k := by
    rw [le_div_iff₀ hk']
    nlinarith only [mul_le_mul_of_nonneg_left hK (show 0 ≤ (W:ℝ)*K by positivity)]
  unfold lower76
  dsimp only [y] at H ⊢
  simp only [Nat.cast_mul,div_eq_mul_inv] at hk'' ⊢ H
  linarith only [H,hk'']
end Stage76
#print axioms Stage76.energy76
