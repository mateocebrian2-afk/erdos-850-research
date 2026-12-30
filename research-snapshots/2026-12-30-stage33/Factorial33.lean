import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Params32
namespace Cubic850.N33
open Real Finset N32
set_option maxHeartbeats 1500000

/-- The elementary trapezoid bound for the logarithm, proved by
monotonicity of (x-1/x)/2-log x on [1,∞). -/
theorem logTrap {x : ℝ} (hx : 1 ≤ x) : log x ≤ (x-x⁻¹)/2 := by
  let f (z : ℝ) := (z-z⁻¹)/2-log z
  have hd (z : ℝ) (hz : 1 ≤ z) :
      HasDerivAt f ((1+z⁻¹^2)/2-z⁻¹) z := by
    have hz0 : z ≠ 0 := by linarith
    have H := (((hasDerivAt_id z).sub ((hasDerivAt_id z).inv hz0)).div_const 2).sub (Real.hasDerivAt_log hz0)
    convert H using 1 <;> simp [f] <;> ring
  have hm : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun z hz => (hd z hz).continuousAt.continuousWithinAt
    · intro z hz
      have hh : 1 ≤ z := interior_subset hz
      exact (hd z hh).differentiableAt.differentiableWithinAt
    · intro z hz
      have hh : 1 ≤ z := interior_subset hz
      rw [(hd z hh).deriv]
      nlinarith only [sq_nonneg (1-z⁻¹)]
  have H := hm (show (1:ℝ) ∈ Set.Ici 1 from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  norm_num [f] at H
  linarith

/-- Stirling-type lower bound without any new external library
dependency. The correction 1/(4n) is exactly the telescoping error of
the elementary trapezoid upper bound on log(1+1/n). -/
theorem factorialSingle (n : ℕ) (hn : 0 < n) :
    ((n:ℝ)+1/2)*log n-n+3/4+1/(4*(n:ℝ)) ≤ log (n.factorial:ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    obtain rfl|hk := Nat.eq_zero_or_pos k
    · norm_num
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
    have hh := logTrap (show 1 ≤ ((k:ℝ)+1)/k by (apply (le_div_iff₀ hk0).mpr;linarith))
    rw [log_div (by positivity) hk0.ne'] at hh
    have he : (((k:ℝ)+1)/k-(((k:ℝ)+1)/k)⁻¹)/2 = (2*k+1)/(2*k*(k+1)) := by field_simp;ring
    rw [he] at hh
    have H := mul_le_mul_of_nonneg_left hh (show 0 ≤ (k:ℝ)+1/2 by positivity)
    have E : ((k:ℝ)+1/2)*((2*k+1)/(2*k*(k+1))) =
        1+1/(4*k)-1/(4*((k:ℝ)+1)) := by field_simp;ring
    rw [E] at H
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul (by positivity) (by positivity)]
    linarith! only [H, ih hk]

/-- A stronger Barnes-product lower bound derived from the certified
Stirling inequality and the elementary log(1+x) inequality. -/
theorem factorialProduct (M : ℕ) :
    (M:ℝ)^2/2*log M-3*(M:ℝ)^2/4 ≤
      ∑ f ∈ range M,log (f.factorial:ℝ) := by
  induction M with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ,Nat.cast_succ]
    obtain rfl|hk := Nat.eq_zero_or_pos k
    · norm_num
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
    have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have H := factorialSingle k hk
    have hconst : 0 ≤ 1/(4*(k:ℝ)) := by positivity
    have hlog := log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1)/k by positivity)
    rw [log_div (by positivity) hk0.ne'] at hlog
    have hstep : log ((k:ℝ)+1)-log k ≤ 1/(k:ℝ) := by
      convert hlog using 1 <;> field_simp <;> ring
    have hh := mul_le_mul_of_nonneg_left hstep (show 0 ≤ ((k:ℝ)+1)^2/2 by positivity)
    have hhi : 1/(k:ℝ) ≤ 1 := (div_le_iff₀ hk0).mpr (by simpa using hk1)
    have he : (((k:ℝ)+1)^2/2)*(1/(k:ℝ))=(k:ℝ)/2+1+1/(2*(k:ℝ)) := by field_simp;ring
    rw [he] at hh
    have hhalf : 1/(2*(k:ℝ))≤1/2 := by
      have hh := mul_le_mul_of_nonneg_right hhi (show (0:ℝ)≤1/2 by norm_num)
      convert hh using 1 <;> ring
    linarith! only [ih,H,hconst,hh,hhalf]

/-- At the smallest row size in profile 32, log M ≥ 12 log 2,
so the stronger product bound saves 6 M log 2. -/
theorem factorialProductSave (M : ℕ) (hM : 4096 ≤ M) :
    (M:ℝ)*((M:ℝ)-1)/2*log M-3*(M:ℝ)^2/4+6*(M:ℝ)*log 2 ≤
      ∑ f : Fin M, log (f.val.factorial:ℝ) := by
  have H := factorialProduct M
  rw [←Fin.sum_univ_eq_sum_range] at H
  have hM' : (4096:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  have h := log_le_log (by positivity : 0 < (2:ℝ)^12) (show (2:ℝ)^12 ≤ (M:ℝ) by norm_num;exact hM)
  rw [log_pow] at h
  norm_num at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (M:ℝ)/2 by positivity)
  linarith only [H,hh]

end Cubic850.N33
#print axioms Cubic850.N33.factorialProduct
#print axioms Cubic850.N33.factorialProductSave
