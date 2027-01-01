import Weights82
import Energy80

namespace Stage82
open Cubic850 Finset Real

/-- Dual threshold xK−3 balances both families of Newton columns. -/
noncomputable def lower82 (W r k : ℝ) : ℝ :=
  let x := (13/9*W+r)/2
  W*x - (9/26)*(x^2 + (x-r)^2) - (3/2)*W - 2*W/k

/-- The extra weight c on the second family shifts the threshold for
    its deficit by at least rK. The remainder family incurs no deficit. -/
theorem energy82 {G W K c : ℕ} {r k : ℝ} (hn : r*K ≤ (c:ℝ))
    (hr : (W:ℝ) ≤ 2*r) (hk : 1 ≤ k) (hK : k ≤ (K:ℝ))
    {f : Fin (W*K) → N20.Idx G (W*K)} (hi : Function.Injective f) :
    lower82 W r k * (K:ℝ)^2 + (3/2)*(W:ℝ)*K*((K:ℝ)-1) ≤
      ((∑ j, wt82 c (f j):ℕ):ℝ) := by
  let y := (13/9*(W:ℝ)+r)/2*K
  have hh : y-3 ≤ 2*(c:ℝ) := by
    unfold y
    linarith only [hn,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) K),
      Nat.cast_nonneg (α:=ℝ) c]
  apply le_trans _ (N20.dual hi (wt82 c) (y-3))
  simp only [Fintype.sum_sum_type,wt82,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,
    max_eq_right (sub_nonpos.mpr hh),sum_const_zero,add_zero,←sub_sub]
  have h1 := Stage80.budget80 G y
  have h2 : ∑ i : Fin G, max (y-3-c-((i.val+i.val/3+i.val/9:ℕ):ℝ)) 0 ≤
      (y-r*K)^2/(2*(13/9)) := by
    apply le_trans _ (Stage80.budget80 G (y-r*K))
    apply sum_le_sum
    intro i _
    exact max_le_max (by linarith only [hn]) le_rfl
  have hk' : 0 < k := by linarith
  have hk'' : (W:ℝ)*K ≤ (W:ℝ)*K^2/k := by
    rw [le_div_iff₀ hk']
    nlinarith only [mul_le_mul_of_nonneg_left hK (show 0 ≤ (W:ℝ)*K by positivity)]
  unfold lower82
  dsimp only [y] at h1 h2 ⊢
  simp only [Nat.cast_add,div_eq_mul_inv,←sub_sub] at hk'' ⊢ h1 h2
  linarith only [h1,h2,hk'',show 0 ≤ (W:ℝ)*K by positivity]

end Stage82
#print axioms Stage82.energy82
