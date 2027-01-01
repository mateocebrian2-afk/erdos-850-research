import SwapPoly78

namespace Stage78
set_option maxHeartbeats 1500000

/-- A common factor of the linear and quadratic evaluations divides
    a nonzero constant. The large linear factor cannot divide the numerator. -/
theorem swapNonzero78 (u x Y : ℤ)
    (hu : 3≤u) (hu15 : u≤15) (hx : 1000000≤|x|) :
    swapDen78 u x * Y - swapNum78 u x ≠ 0 := by
  intro h
  have E := sub_eq_zero.mp h
  let D := 3*u+2*(u+1)*x
  have hD : D ∣ 27*u^2*(u+2) := by
    refine ⟨4*(u+1)^2*u*Y - (2*(2-u)*(u+1)*x + u*(u-2)*(4*u+7)), ?_⟩
    unfold D
    unfold swapDen78 swapNum78 at E
    linear_combination -4*(u+1)^2*E
  have hDlarge : 1000000 < |D| := by
    apply lt_abs.mpr
    unfold D
    rcases le_abs.mp hx with hx|hx
    · left; nlinarith
    · right; nlinarith
  have hQ : 27*u^2*(u+2) ≤ 27*(15:ℤ)^2*(15+2) := by
    have hu0 : 0≤u := by omega
    gcongr
  have hu0 : 0<u := by omega
  have hAbs : |D| ∣ 27*u^2*(u+2) := by
    rcases le_total 0 D with h|h
    · rw [abs_of_nonneg h]; exact hD
    · rw [abs_of_nonpos h]; exact neg_dvd.mpr hD
  have K := Int.le_of_dvd (by positivity : 0<27*u^2*(u+2)) hAbs
  omega

theorem swapSize78 (u x Y Z : ℤ) (hu : 3≤u) (hu15 : u≤15)
    (hY : 0≤Y) (hZ : 1≤Z) (hx : |x|≤2*Z) :
    |swapDen78 u x * Y - swapNum78 u x| ≤ 5000*Z*max Y Z := by
  have hu0 : 0≤u := by omega
  have hZ0 : 0≤Z := by omega
  have h1 : |3*u^2|≤675 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have h2u : 0≤u-2 := by omega
  have h2 : |2*u*(u-2)*x|≤ 390*(2*Z) := by
    rw [abs_mul,abs_of_nonneg (by
             positivity : 0≤2*u*(u-2))]
    exact mul_le_mul (by nlinarith) hx (abs_nonneg _) (by norm_num)
  have h3 : |(2-u)*x^2|≤13*(2*Z)^2 := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul (by rw [abs_le]; omega) (pow_le_pow_left₀ (abs_nonneg _) hx _)
      (by positivity) (by norm_num)
  have h4 : |2*u*(u+1)*x|≤ 480*(2*Z) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*u*(u+1))]
    exact mul_le_mul (by nlinarith) hx (abs_nonneg _) (by norm_num)
  have ha : |swapNum78 u x|≤2000*Z^2 := by
    unfold swapNum78
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
    nlinarith only [h1,h2,h3,hZ]
  have hb : |swapDen78 u x|≤2000*Z := by
    unfold swapDen78
    apply (abs_add_le _ _).trans
    linarith only [h1,h4,hZ]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hY]
  have H := mul_le_mul hb (le_max_left Y Z) hY (by positivity)
  have K := mul_le_mul_of_nonneg_left (le_max_right Y Z) hZ0
  linarith only [H,K,ha,mul_nonneg hZ0 (hZ0.trans (le_max_right Y Z))]

end Stage78
#print axioms Stage78.swapNonzero78
#print axioms Stage78.swapSize78
