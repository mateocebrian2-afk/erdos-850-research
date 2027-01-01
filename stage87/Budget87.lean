import Factor87
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Factorization

namespace Stage87
open Real Erdos850.N40 Cubic850.N38
set_option maxHeartbeats 800000

private theorem log_three_up : log 3 ≤ 1.1 := by
  have h := log_le_log (by norm_num : (0:ℝ) < 3^29)
    (by norm_num : (3:ℝ)^29 ≤ 2^46)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith only [h, log_two_lt_d9]

private theorem factorial87 (n : ℕ) :
    log (primeD 3 n) ≤ 1.65*(n:ℝ) := by
  have h := Nat.factorization_factorial_le_div_pred Nat.prime_three n
  rw [Nat.factorization_def _ Nat.prime_three] at h
  have hv : 2*(padicValNat 3 n.factorial:ℝ) ≤ n := by
    exact_mod_cast (show 2*padicValNat 3 n.factorial ≤ n by omega)
  unfold primeD
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add]
  have hu := mul_le_mul_of_nonneg_left log_three_up
    (by positivity : 0 ≤ (n:ℝ) + padicValNat 3 n.factorial)
  linarith only [hu,hv]

/-- The extra factor 3 is absorbed at these degrees. -/
theorem budget87 {n : ℕ} (hn : 300 ≤ n) (hg : (n:ℝ)/5 ≤ log (G n)) :
    (primeD 3 n:ℝ) / G n * (3 * 128^n) ≤ exp (6.306*(n:ℝ)) := by
  have hd : 0 < primeD 3 n := by unfold primeD; positivity
  have hp := G_pos n
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_exp,Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,show (128:ℝ)=2^7 by norm_num,Real.log_pow]
  push_cast
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hn', hg, log_three_up, factorial87 n,
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) n)]

/-- A cubic root whose cube is at most 2^c M has too small a height
    for either of the two consecutive linear forms. -/
theorem small87 {c M y n : ℕ} (hc : 4200 ≤ c) (hn : 14*n ≤ c+28)
    (hy : 0 < y) (hy3 : y^3 ≤ 2^c*M) (hm : M^50 ≤ 2^c ∨ (21000 ≤ c ∧ M^22 ≤ 2^c)) :
    18 * (y:ℝ) * exp (6.306*(n:ℝ)) < 2^c := by
  have hm0 : 0 < M := Nat.pos_of_ne_zero (by
    intro h; rw [h,mul_zero] at hy3
    exact (by positivity : 0 < y^3).not_ge hy3)
  have hy' := log_le_log (by positivity : 0 < (y:ℝ)^3)
    (by exact_mod_cast hy3 : (y:ℝ)^3 ≤ 2^c*M)
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at hy'
  push_cast at hy'
  have hn' : 14*(n:ℝ) ≤ c+28 := by exact_mod_cast hn
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow]
  have h18 : log 18 ≤ 4 := by
    have hu := log_le_log (by norm_num : (0:ℝ) < 18) (by norm_num : (18:ℝ) ≤ 2^5)
    rw [Real.log_pow] at hu
    push_cast at hu
    linarith only [hu, log_two_lt_d9]
  have h2 := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) c)
  rcases hm with hm|⟨hc',hm⟩
  · have hc' : (4200:ℝ) ≤ c := by exact_mod_cast hc
    have hm' := log_le_log (by positivity : 0 < (M:ℝ)^50)
      (by exact_mod_cast hm : (M:ℝ)^50 ≤ 2^c)
    rw [Real.log_pow,Real.log_pow] at hm'
    push_cast at hm'
    linarith only [hm',hy',hc',hn',h18,h2]
  · have hc'' : (21000:ℝ) ≤ c := by exact_mod_cast hc'
    have hm' := log_le_log (by positivity : 0 < (M:ℝ)^22)
      (by exact_mod_cast hm : (M:ℝ)^22 ≤ 2^c)
    rw [Real.log_pow,Real.log_pow] at hm'
    push_cast at hm'
    linarith only [hm',hy',hc'',hn',h18,h2]

end Stage87
