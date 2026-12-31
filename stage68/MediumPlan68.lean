import LowPlan68
import Mathlib.Analysis.Complex.ExponentialBounds
namespace Cubic850
open Real
set_option maxHeartbeats 0

/-- Fixed small-height plan. The large prime threshold gives t≥31w;
    the much smaller height ratio L=2 permits an explicit plan on
    195≤w≤309, rather than the previous L=34 cutoff at 309. -/
theorem mediumGap68 (w : ℝ) (hw : 195≤w) :
    upper21 13 13 w 13.03 1.03 460 160 < lower21 13 13 460 := by
  let A : ℝ := √(13^2-1)*13.03/w
  have hwpos : 0<w := by linarith
  have hs : √(13^2-1:ℝ)≤13 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hA0 : 0≤A := by unfold A; positivity
  have hA : A≤0.869 := by
    unfold A
    apply (div_le_iff₀ hwpos).mpr
    linarith only [mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ)≤13.03),hw]
  have hrad : √(A^2+(0.631*1.03)^2)≤1.086 := by
    apply (sqrt_le_left (by norm_num)).mpr
    nlinarith only [sq_nonneg A, mul_nonneg hA0 (sub_nonneg.mpr hA),
      mul_nonneg (show (0:ℝ)≤0.869 by norm_num) (sub_nonneg.mpr hA)]
  have hroot : √(13*(13^2-1)*13*1.03:ℝ)≤172 := by
    exact (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hfirst : √(13*(13^2-1)*13*1.03:ℝ)/12*(A+0.631*1.03+√(A^2+(0.631*1.03)^2))≤37.34 := by
    have H := mul_le_mul (div_le_div_of_nonneg_right hroot (by norm_num : (0:ℝ)≤12))
      (show A+0.631*1.03+√(A^2+(0.631*1.03)^2)≤2.605 by linarith only [hA,hrad])
      (by positivity) (by norm_num)
    exact H.trans (by norm_num)
  have hlog160 : log (160:ℝ)≤5.108 := by
    rw [show (160:ℝ)=2^7*1.25 by norm_num,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<1.25 by norm_num)
    norm_num at H ⊢
    linarith only [H,log_two_lt_d9]
  have hlog11960 : log (11960:ℝ)≤9.716 := by
    have H := log_le_log (by norm_num : (0:ℝ)<11960) (show (11960:ℝ)≤2^14 by norm_num)
    rw [log_pow] at H
    norm_num at H
    linarith only [H,log_two_lt_d9]
  have hsecond : (13:ℝ)/2*((log 160+1.5)/1.098+2*log (2*13*460)/(460*1.098))≤39.4 := by
    norm_num
    linarith only [hlog160,hlog11960]
  unfold upper21 lower21
  dsimp only
  change √(13*(13^2-1)*13*1.03:ℝ)/12*(A+0.631*1.03+√(A^2+(0.631*1.03)^2))+
    (13:ℝ)/2*((log 160+1.5)/1.098+2*log (2*13*460)/(460*1.098)) < (13^2-13:ℝ)/2
  linarith only [hfirst,hsecond]

theorem mediumFeasible68 (t : Nat) (w : ℝ) (hw : 195≤w) (hw' : w≤309)
    (ht : 31*w≤t) : feasible21 t w 2 := by
  let K := t/13
  have htN : 6045≤t := by exact_mod_cast (show (6045:ℝ)≤t by linarith only [hw,ht])
  have hK : 460≤K := by unfold K; omega
  have hKreal : (460:ℝ)≤K := by exact_mod_cast hK
  have hstep : 13*K≤t ∧ t≤13*K+12 := by unfold K; omega
  refine ⟨13,13,K,13,13.03,1.03,460,160,?_⟩
  constructor
  · decide
  · decide
  · decide
  · norm_num
  · exact hKreal
  · norm_num
  · norm_num
  · exact_mod_cast hstep.1
  · have H : (t:ℝ)≤13*K+12 := by exact_mod_cast hstep.2
    linarith only [H,hKreal]
  · norm_num
  · norm_num
  · norm_num
  · linarith only [hw']
  · have hwpos : 0<w := by linarith
    have H : (13:ℝ)/w≤0.07 := (div_le_iff₀ hwpos).mpr (by linarith only [hw])
    norm_num
    linarith only [H]
  · exact mediumGap68 w hw

theorem extendedFeasible68 (t : Nat) (w : ℝ) (hw : 195≤w) (hw' : w≤1000)
    (ht : 31*w≤t) : feasible21 t w 2 := by
  by_cases H : w≤309
  · exact mediumFeasible68 t w hw H ht
  · exact lowFeasible68 t w (by linarith) hw' ht
#print axioms Cubic850.extendedFeasible68
end Cubic850
