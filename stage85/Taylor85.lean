import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace Stage85
open Real Finset
set_option maxHeartbeats 800000

private theorem scaleExp85 : exp 2.6 ≤ 14 := by
  have he : exp 1 ≤ 2.72 := by linarith only [exp_one_lt_d9]
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ)≠0) (by norm_num)
  rw [← Real.exp_nat_mul,show ((5:ℕ):ℝ)*2.6 = (13:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le he 13).trans (by norm_num)

private theorem nextTerm85 {J : ℕ} {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 0.07*J) :
    x^J/J.factorial ≤ exp (-1.62*J) := by
  have ht := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 14*x by positivity) (J+1)
  rw [Finset.sum_range_succ] at ht
  have h : (14*x)^J / (J.factorial : ℝ) ≤ exp (14*x) :=
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)).trans ht
  apply le_of_mul_le_mul_left _ (exp_pos ((J:ℝ)*2.6))
  rw [← Real.exp_add,Real.exp_nat_mul]
  calc
    _ ≤ 14^J * (x^J / (J.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le scaleExp85 _) (by positivity)
    _ = (14*x)^J / (J.factorial:ℝ) := by rw [mul_pow,mul_div_assoc]
    _ ≤ exp (14*x) := h
    _ ≤ _ := exp_le_exp.mpr (by linarith only [hb])

/-- Real Taylor polynomial and error at a perturbed argument.
    The perturbation can have either sign. -/
theorem taylorAbs85 {J : ℕ} {x δ : ℝ} (hJ : 100 ≤ J)
    (hx : 0 ≤ x) (hb : x ≤ 0.07*J) (hd : |δ| ≤ exp (-3*J)) :
    |exp (x+δ) - ∑ n ∈ Finset.range J, x^n/n.factorial| ≤ exp (-1.55*J) ∧
    0 ≤ (∑ n ∈ Finset.range J, x^n/n.factorial) ∧
    (∑ n ∈ Finset.range J, x^n/n.factorial) ≤ exp (0.07*J) := by
  refine ⟨?_,Finset.sum_nonneg fun _ _ => by positivity,
    (sum_le_exp_of_nonneg hx J).trans (exp_le_exp.mpr hb)⟩
  have hJ' : (100:ℝ) ≤ J := by exact_mod_cast hJ
  have hxc : ‖(x:ℂ)‖ / J.succ ≤ 1 / 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    apply (div_le_iff₀ (by positivity : 0 < (J.succ:ℝ))).mpr
    push_cast
    linarith only [hb,hJ']
  have ht : |exp x - ∑ n ∈ Finset.range J, x^n/n.factorial| ≤
      |x|^J / J.factorial * 2 := by
    convert Complex.exp_bound' hxc using 2 <;> norm_cast
  rw [abs_of_nonneg hx] at ht
  have hd1 : |δ| ≤ 1 := hd.trans (exp_le_one_iff.mpr (by linarith only [hJ']))
  have he : |exp (x+δ) - exp x| ≤ 2*exp (-1.62*J) := by
    rw [exp_add,←mul_sub_one,abs_mul,abs_of_pos (exp_pos _)]
    calc
      _ ≤ exp x*(2*exp (-3*J)) :=
        mul_le_mul_of_nonneg_left ((Real.abs_exp_sub_one_le hd1).trans
          (mul_le_mul_of_nonneg_left hd (by norm_num))) (exp_pos _).le
      _ = 2*exp (x+ -3*J) := by rw [exp_add];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith only [hb,hJ'])) (by norm_num)
  apply (abs_sub_le _ (exp x) _).trans
  have hc : (4:ℝ) ≤ exp (0.07*J) := by
    linarith only [Real.add_one_le_exp (0.07*J),hJ']
  calc
    _ ≤ 4*exp (-1.62*J) := by linarith only [he,ht,nextTerm85 hx hb]
    _ ≤ exp (0.07*J)*exp (-1.62*J) := mul_le_mul_of_nonneg_right hc (exp_pos _).le
    _ = exp (-1.55*J) := by rw [←exp_add];congr 1;ring

theorem taylor85 {J : ℕ} {x δ : ℝ} (hJ : 100 ≤ J)
    (hx : 0 ≤ x) (hb : x ≤ 0.07*J) (hd0 : 0 ≤ δ) (hd : δ ≤ exp (-3*J)) :
    |exp (x+δ) - ∑ n ∈ Finset.range J, x^n/n.factorial| ≤ exp (-1.55*J) ∧
    0 ≤ (∑ n ∈ Finset.range J, x^n/n.factorial) ∧
    (∑ n ∈ Finset.range J, x^n/n.factorial) ≤ exp (0.07*J) :=
  taylorAbs85 hJ hx hb (by rwa [abs_of_nonneg hd0])

end Stage85
#print axioms Stage85.taylorAbs85
#print axioms Stage85.taylor85

