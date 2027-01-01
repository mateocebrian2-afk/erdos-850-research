import Shift80
import Box79
import Infinite80

namespace Stage80
open Cubic850 Stage77 Stage78 Stage79 Real
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 8000

/-- Two iterations of the variable determinant, then exponential growth.
    The finite prime range replaces the external logarithmic forms hypothesis. -/
theorem localCoarse80 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hp : p ≤ 3^5000) :
    (t:ℝ)*log 3 < 1642*log p ∧ (d:ℝ) < 3000000000000000 := by
  obtain ⟨w,_,_,he,_⟩ := window77 h hpmin hca
  have hpL := primeLog79 hpmin
  have hp0 : 0 < log p := by linarith only [hpL]
  have hP := log_le_log (show (0:ℝ)<p by exact_mod_cast (show 0<p by omega))
    (show (p:ℝ) ≤ 3^5000 by exact_mod_cast hp)
  rw [Real.log_pow] at hP
  push_cast at hP
  have hP' : log p ≤ 5500 := by linarith only [hP,logThreeUpper78]
  have hLL : log (log p) ≤ 9.1 := by
    have H := log_le_log hp0 (hP'.trans (by norm_num : (5500:ℝ)≤2^13))
    rw [Real.log_pow] at H
    push_cast at H
    linarith only [H,Real.log_two_lt_d9]
  have hw : w < 2700 := by
    apply (shiftW80 h hpmin hca he).trans_le
    apply max_le (by norm_num)
    have hpos := log_nonneg (show 1 ≤ log p by linarith only [hpL])
    have hh : 20+3.45*log (log p) ≤ 51.4 := by linarith only [hLL]
    exact (pow_le_pow_left₀ (by positivity) hh 2).trans (by norm_num)
  have huw := uSmall79 h hpmin hca
  rw [←he] at huw
  have hu : (u:ℝ)<w := lt_of_mul_lt_mul_right huw hp0.le
  have hu' := hu.trans hw
  have hw0 : 0<w := (Nat.cast_nonneg _).trans_lt hu
  have ht : (t:ℝ) ≤ 13500000 := by
    apply le_of_mul_le_mul_right _ (log_pos (show (1:ℝ)<3 by norm_num))
    linarith only [he,mul_le_mul_of_nonneg_left hP hw0.le,
      mul_lt_mul_of_pos_right hw (log_pos (show (1:ℝ)<3 by norm_num))]
  have hd0 : 0 < (d:ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,_,hd',_⟩ := h
    exact_mod_cast (show 0<d by omega)
  have hd {V : ℝ} (hV : max 29 (log ((d:ℝ)*log p)) ≤ V) :
      (d:ℝ) < 25*V^2*2700*13500000 := by
    apply (variableAll79 h hca hpL).trans_le
    gcongr
  have hL : max 29 (log ((d:ℝ)*log p)) ≤ 5000 := by
    apply max_le (by norm_num)
    rw [Real.log_mul hd0.ne' hp0.ne']
    linarith only [gap79 h hpmin hca,hP',hLL]
  have hL' : max 29 (log ((d:ℝ)*log p)) ≤ 54 := by
    apply max_le (by norm_num)
    have hdp : (d:ℝ)*log p ≤ 2^77 := by
      exact (mul_le_mul (hd hL).le hP' hp0.le (by positivity)).trans (by norm_num)
    have H := log_le_log (by positivity) hdp
    rw [Real.log_pow] at H
    push_cast at H
    linarith only [H,Real.log_two_lt_d9]
  have hd' : (d:ℝ) < 3000000000000000 := (hd hL').trans_le (by norm_num)
  refine ⟨?_,hd'⟩
  rw [←he]
  apply mul_lt_mul_of_pos_right _ hp0
  by_contra! hbig
  have h40 : 40 ≤ √w :=
    (le_sqrt (by norm_num) hw0.le).mpr (by linarith only [hbig])
  have hg : 3000000000000000 ≤ target80 (√w) := by
    calc
      (3000000000000000:ℝ) ≤ 2.71^36 := by norm_num
      _ ≤ (exp 1)^36 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [exp_one_gt_d9]) _
      _ ≤ target80 (√w) := by
        rw [←Real.exp_nat_mul,target80,exp_le_exp]
        push_cast
        linarith only [h40]
  have H := (growth80 h hpmin hca he (by linarith only [hbig])).2
  linarith only [H,hd',hw0,hg]

end Stage80
#print axioms Stage80.localCoarse80
