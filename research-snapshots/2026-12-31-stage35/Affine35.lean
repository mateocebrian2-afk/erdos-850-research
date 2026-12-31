import Fast34
namespace Cubic850.N35
open Finset
set_option maxHeartbeats 1500000

def den (x y : ℚ) : ℤ := (x.den:ℤ)*y.den
def num (x y : ℚ) (k : ℕ) : ℤ := x.num*y.den+(k:ℤ)*y.num*x.den
theorem den_pos (x y : ℚ) : 0 < den x y := by unfold den; positivity

theorem affine_eq (x y : ℚ) (k : ℕ) :
    (num x y k:ℚ)/(den x y:ℚ)=x+(k:ℚ)*y := by
  have hx := Rat.num_div_den x
  have hy := Rat.num_div_den y
  have hdx : (x.den:ℚ)≠0 := by exact_mod_cast x.den_nz
  have hdy : (y.den:ℚ)≠0 := by exact_mod_cast y.den_nz
  unfold den num
  push_cast
  field_simp at hx hy ⊢
  linear_combination (y.den:ℚ)*hx+(k:ℚ)*(x.den:ℚ)*hy

theorem affine_abs {x y : ℚ} {n k : ℕ} (hk : k≤n)
    (h0 : |x|≤1) (h1 : |x+(n:ℚ)*y|≤1) : |x+(k:ℚ)*y|≤1 := by
  have hk0 : 0≤(k:ℚ) := by positivity
  have hk1 : (k:ℚ)≤n := by exact_mod_cast hk
  rw [abs_le] at h0 h1 ⊢
  rcases le_total 0 y with hy|hy
  · have H := mul_le_mul_of_nonneg_right hk1 hy
    have H' := mul_nonneg hk0 hy
    constructor <;> linarith
  · have H := mul_le_mul_of_nonpos_right hk1 hy
    have H' := mul_nonpos_of_nonneg_of_nonpos hk0 hy
    constructor <;> linarith

end Cubic850.N35
