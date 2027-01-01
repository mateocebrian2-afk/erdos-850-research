import Factor81
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Stage81
open Real

/-- After the common factor is extracted, the coefficient bound costs
    at most 5m in the natural logarithm. The single exponential-series
    term of index m supplies the factorial lower bound. -/
theorem mass81 (s m D : ℕ) (hs : s=1 ∨ s=2) (hm : 1000 ≤ m)
    (hD : 0<D) (hfac : m.factorial ≤ 2^m*D) :
    let K := 3*m+s
    (K:ℝ)*Real.log 2 + (m+1:ℝ)*Real.log K ≤ Real.log D + 5*(m:ℝ) := by
  intro K
  have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hk0 : 0 < (K:ℝ) := by exact_mod_cast (show 0<K by unfold K; omega)
  have hk : (K:ℝ) ≤ 3.002*m := by
    have H : K ≤ 3*m+2 := by unfold K; omega
    have H' : (K:ℝ) ≤ 3*m+2 := by exact_mod_cast H
    linarith
  have h2 : log 2 ≤ 0.694 := by linarith only [log_two_lt_d9]
  have hfac' : (m.factorial:ℝ) ≤ 2^m*(D:ℝ) := by exact_mod_cast hfac
  have hlog : (m:ℝ)*log m ≤ m + m*log 2 + log D := by
    have hf0 : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
    have H := (div_le_iff₀ hf0).mp (pow_div_factorial_le_exp (m:ℝ) hm0.le m)
    have h := log_le_log (pow_pos hm0 m)
      (H.trans (mul_le_mul_of_nonneg_left hfac' (exp_pos _).le))
    rw [log_pow,log_mul (by positivity) (by positivity),log_exp,
      log_mul (by positivity) (by positivity),log_pow] at h
    linarith only [h]
  have hratio : log K ≤ log m + 1.15 := by
    have H := log_le_sub_one_of_pos (show 0 < (K:ℝ)/(2^2*m) by positivity)
    have h := (div_le_iff₀ (show 0 < (2:ℝ)^2*m by positivity)).mpr
      (show (K:ℝ) ≤ 0.751*(2^2*m) by linarith only [hk,hm0])
    rw [log_div hk0.ne' (by positivity),log_mul (by norm_num) hm0.ne',log_pow] at H
    push_cast at H
    linarith only [H,h,h2]
  have hl : log K ≤ 0.01*m := by
    have H := log_le_sub_one_of_pos (show 0 < (K:ℝ)/2^12 by positivity)
    rw [log_div hk0.ne' (by norm_num),log_pow] at H
    push_cast at H
    linarith only [H,hk,h2,hm']
  linarith only [hlog,hl,hk,hm0,mul_le_mul_of_nonneg_left hratio hm0.le,
    mul_le_mul_of_nonneg_left h2 hm0.le,mul_le_mul_of_nonneg_left h2 hk0.le]

end Stage81

#print axioms Stage81.mass81
