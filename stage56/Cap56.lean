import Closure56
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Stage56
open Stage55
set_option maxHeartbeats 0

/-- Exact rational bound, not a floating-point approximation. -/
theorem logAtCap56 : Real.log (60*420000000000 : ℝ)<31 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  have he : (271/100 : ℝ)<Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp : (271/100 : ℝ)^31<(Real.exp 1)^31 :=
    pow_lt_pow_left₀ he (by norm_num) (by decide)
  have he31 : Real.exp 31=(Real.exp 1)^31 := by
    simpa using Real.exp_nat_mul 1 31
  rw [he31]
  exact lt_trans (by norm_num) hp

/-- A tangent inequality for log reduces the analytic cap to exact
    rational linear arithmetic.  The asserted weighted Matveev
    specialization is deliberately a separate hypothesis. -/
theorem capFromLog56 (b : ℝ) (hb : 0<b)
    (h : b < 1+13100000000*Real.log (60*b)) : b<420000000000 := by
  by_contra! hbig
  have hdiv : 0 < b/(420000000000:ℝ) := div_pos hb (by norm_num)
  have ht := Real.log_le_sub_one_of_pos hdiv
  have heq : Real.log (60*b)=Real.log (60*420000000000:ℝ)+Real.log (b/420000000000) := by
    rw [←Real.log_mul (by norm_num) (ne_of_gt hdiv)]
    congr 1
    ring
  have hlog := logAtCap56
  rw [heq] at h
  have hlo : Real.log (60*420000000000:ℝ)+Real.log (b/420000000000) <
      31+(b/420000000000-1) := add_lt_add_of_lt_of_le hlog ht
  have hmul := mul_lt_mul_of_pos_left hlo (by norm_num : (0:ℝ)<13100000000)
  have hbound : b < 1+13100000000*(31+(b/420000000000-1)) :=
    h.trans (add_lt_add_left hmul 1)
  ring_nf at hbound
  linarith only [hbound,hbig]

theorem normalizedCap56 (s : Input55)
    (h : (s.b:ℝ) < 1+13100000000*Real.log (60*(s.b:ℝ))) : s.B<420000000000 := by
  have hb : (0:ℝ)<s.b := by exact_mod_cast s.bpos
  have hbb : s.b<420000000000 := by exact_mod_cast capFromLog56 s.b hb h
  have hg : 0<s.g := by
    by_contra! hz
    have H := s.bFactor
    rw [show s.g=0 by omega,mul_zero] at H
    exact (Nat.ne_of_gt s.bpos) H.symm
  have hB : s.B≤s.b := by
    rw [←s.bFactor]
    exact Nat.le_mul_of_pos_right _ hg
  exact hB.trans_lt hbb

theorem arithmeticClosureFromLog56 (s : Input55) (hc : FiniteChecks56)
    (hlog : (s.b:ℝ) < 1+13100000000*Real.log (60*(s.b:ℝ))) : False :=
  arithmeticClosure56 s hc (normalizedCap56 s hlog)

end Stage56
#print axioms Stage56.logAtCap56
#print axioms Stage56.capFromLog56
#print axioms Stage56.normalizedCap56
#print axioms Stage56.arithmeticClosureFromLog56
