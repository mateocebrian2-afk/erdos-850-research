import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace BothLeftMatveev

-- The two displayed analytic estimates are input; this combines them.
theorem cascade {H R h : ℝ} (hh : 0 < h)
    (hr : R < 400000000000 * h)
    (hH : H < 30000000000000 * R * h) :
    H < 12000000000000000000000000 * h^2 := by
  have hm := mul_lt_mul_of_pos_right hr (show 0 < 30000000000000 * h by positivity)
  nlinarith

-- At the hypothetical large height, the logarithmic estimate is
-- h < 81 + 2(y-1), y = sqrt(H / 10^33).
theorem initial_cutoff {H h y : ℝ}
    (hy : 1 ≤ y) (hh : 0 < h)
    (heq : H = (10:ℝ)^33 * y^2)
    (hlog : h < 81 + 2*(y-1))
    (hH : H < 12000000000000000000000000 * h^2) : False := by
  have hle : h ≤ 81*y := by linarith
  have hsq : h^2 ≤ (81*y)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 81*y+h by linarith)]
  have hm := mul_le_mul_of_nonneg_left hsq
    (show (0:ℝ) ≤ 12000000000000000000000000 by norm_num)
  have hy2 : 1 ≤ y^2 := by nlinarith [sq_nonneg (y-1)]
  norm_num at heq hm
  nlinarith

theorem log_rebase {H y : ℝ} (hy : 1 ≤ y)
    (heq : H = (10:ℝ)^33*y^2)
    (h0 : 1 + Real.log (2*(10:ℝ)^33) < 81) :
    1+Real.log (2*H) < 81+2*(y-1) := by
  have hyp : 0 < y := by linarith
  have hp : (0:ℝ) < 2*10^33 := by norm_num
  have hy2 : y^2 ≠ 0 := by positivity
  have hmul : 2*H = (2*(10:ℝ)^33)*y^2 := by rw [heq]; ring
  rw [hmul, Real.log_mul (ne_of_gt hp) hy2, Real.log_pow]
  have hl := Real.log_le_sub_one_of_pos hyp
  norm_num at h0 ⊢
  linarith

-- The coefficient and lattice size inequalities are independent of log approximation.
theorem lattice_norm_contradiction {B x y z w : ℝ} (hB : 0 < B)
    (hx : x^2 ≤ B^2) (hy : y^2 ≤ B^2) (hz : z^2 ≤ B^2)
    (hw : w^2 ≤ 81*B^2) :
    x^2+y^2+z^2+w^2 < 100*B^2 := by
  have hp : 0 < B^2 := by positivity
  linarith

theorem last_coordinate_bound {B t e : ℝ} (hB : 0 ≤ B)
    (ht : |t| ≤ B) (he : |e| ≤ 8*B) :
    |t+e| ≤ 9*B := by
  calc
    |t+e| ≤ |t|+|e| := abs_add_le _ _
    _ ≤ 9*B := by linarith

theorem shrink_r {r a B C γ : ℝ} (hr : 1 < r) (hB : 0 < B)
    (hC : 2 < C) (ha : a ≤ B/2) (hγ : B/C < γ)
    (hupper : γ < a/(r-1)) : r < C := by
  have hC0 : 0 < C := by linarith
  have hr0 : 0 < r-1 := by linarith
  have hd : B/C < a/(r-1) := lt_trans hγ hupper
  have hp : B*(r-1) < a*C := (div_lt_div_iff₀ hC0 hr0).mp hd
  have haC := mul_le_mul_of_nonneg_right ha hC0.le
  have hsub : B*(r-1) < B*(C/2) := by nlinarith
  have hbound := (mul_lt_mul_left hB).mp hsub
  linarith

-- Numerical chain, with conservative logarithmic upper bounds.
theorem step1 : (30000000000000:ℕ)*257*81 < 10^18 := by norm_num
theorem step2 : (30000000000000:ℕ)*149*45 < 3*10^17 := by norm_num
theorem step3 : (30000000000000:ℕ)*144*44 < 2*10^17 := by norm_num
theorem initial_constant : (12000000000000000000000000:ℕ)*81^2 < 10^33 := by norm_num
theorem count_pairs : (240:ℕ)^2 = 57600 := by norm_num

theorem cap_from_height {H c d : ℝ} (hH : H < 240)
    (hc : c/2 ≤ H) (hd : d/2 ≤ H) : c < 480 ∧ d < 480 := by
  constructor <;> linarith

#print axioms cascade
#print axioms initial_cutoff
#print axioms log_rebase
#print axioms lattice_norm_contradiction
#print axioms last_coordinate_bound
#print axioms shrink_r
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms initial_constant
#print axioms count_pairs
#print axioms cap_from_height
end BothLeftMatveev
