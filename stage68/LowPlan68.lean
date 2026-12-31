import TernaryLow67
import Mathlib.Analysis.Complex.ExponentialBounds
namespace Cubic850
open Real
set_option maxHeartbeats 0

/-- Fixed small-height plan. The large prime threshold gives t≥31w;
    the much smaller height ratio L=2 permits an explicit plan on
    309≤w≤1000, rather than the previous L=34 cutoff at 1000. -/
theorem lowGapPlan68 (w : ℝ) (hw : 309≤w) :
    upper21 16 18 w 16.16 1 500 500 < lower21 16 16 500 := by
  let A : ℝ := √(18^2-1)*16.16/w
  have hwpos : 0<w := by linarith
  have hs : √(18^2-1:ℝ)≤18 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hA0 : 0≤A := by unfold A; positivity
  have hA : A≤0.942 := by
    unfold A
    apply (div_le_iff₀ hwpos).mpr
    linarith only [mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ)≤16.16),hw]
  have hrad : √(A^2+0.631^2)≤1.135 := by
    apply (sqrt_le_left (by norm_num)).mpr
    nlinarith only [sq_nonneg A, mul_nonneg hA0 (sub_nonneg.mpr hA),
      mul_nonneg (show (0:ℝ)≤0.942 by norm_num) (sub_nonneg.mpr hA)]
  have hroot : √(16*(16^2-1)*18*1:ℝ)≤272 := by
    exact (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hfirst : √(16*(16^2-1)*18*1:ℝ)/12*(A+0.631+√(A^2+0.631^2))≤62 := by
    have H := mul_le_mul (div_le_div_of_nonneg_right hroot (by norm_num : (0:ℝ)≤12))
      (show A+0.631+√(A^2+0.631^2)≤2.708 by linarith only [hA,hrad])
      (by positivity) (by norm_num)
    exact H.trans (by norm_num)
  have hlog500 : log (500:ℝ)≤6.246 := by
    have H := log_le_log (by norm_num : (0:ℝ)<500) (show (500:ℝ)≤2^9 by norm_num)
    rw [log_pow] at H
    norm_num at H
    linarith only [H,log_two_lt_d9]
  have hlog16000 : log (16000:ℝ)≤9.716 := by
    have H := log_le_log (by norm_num : (0:ℝ)<16000) (show (16000:ℝ)≤2^14 by norm_num)
    rw [log_pow] at H
    norm_num at H
    linarith only [H,log_two_lt_d9]
  have hsecond : (16:ℝ)/2*((log 500+1.5)/1.098+2*log (2*16*500)/(500*1.098))≤57 := by
    norm_num
    linarith only [hlog500,hlog16000]
  unfold upper21 lower21
  dsimp only
  change √(16*(16^2-1)*18*1:ℝ)/12*(A+0.631*1+√(A^2+(0.631*1)^2))+
    (16:ℝ)/2*((log 500+1.5)/1.098+2*log (2*16*500)/(500*1.098)) < (16^2-16:ℝ)/2
  simp only [mul_one]
  linarith only [hfirst,hsecond]

theorem lowFeasible68 (t : Nat) (w : ℝ) (hw : 309≤w) (hw' : w≤1000)
    (ht : 31*w≤t) : feasible21 t w 2 := by
  let K := t/16
  have htN : 9579≤t := by exact_mod_cast (show (9579:ℝ)≤t by linarith only [hw,ht])
  have hK : 500≤K := by unfold K; omega
  have hKreal : (500:ℝ)≤K := by exact_mod_cast hK
  have hstep : 16*K≤t ∧ t≤16*K+15 := by unfold K; omega
  refine ⟨16,18,K,16,16.16,1,500,500,?_⟩
  constructor
  · decide
  · decide
  · decide
  · norm_num
  · exact hKreal
  · norm_num
  · norm_num
  · exact_mod_cast hstep.1
  · have H : (t:ℝ)≤16*K+15 := by exact_mod_cast hstep.2
    linarith only [H,hKreal]
  · norm_num
  · norm_num
  · norm_num
  · linarith only [hw']
  · have hwpos : 0<w := by linarith
    have H : (18:ℝ)/w≤0.06 := (div_le_iff₀ hwpos).mpr (by linarith only [hw])
    norm_num
    linarith only [H]
  · exact lowGapPlan68 w hw

#print axioms Cubic850.lowFeasible68
end Cubic850
