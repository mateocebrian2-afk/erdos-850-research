import SmCore90

namespace Stage90
open Cubic850 Stage89 Real
set_option maxHeartbeats 2400000

/-- Fixed aspect ratio 0.63 and extraction of the full u from the second
    logarithm. Small and large heights use distinct rounding bounds. -/
theorem smRatio90 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32)
    {w : ℝ} (he : w*log p = (t:ℝ)*log 3) (hw : 300 ≤ w)
    (L E : ℝ) (hL : L ≤ 0.275)
    (hlog : log d ≤ E*log p + log 3.7)
    (hcost : ((1+1.26/10000)*0.041 + (0.37+1.26/10000)*E +
      (3*L-1/64))*(1+1/10000) < 6*0.63*0.37) :
    L*b*u < w := by
  obtain ⟨hp17,hp32,_,_,_,_,_,_,_,hdeep⟩ := smCore90 H hca hmax
  have hp0 : 0 < log p := by linarith only [hp17]
  have hw' : 300 ≤ (t:ℝ)*log 3/log p := by rwa [←he,mul_div_cancel_right₀ _ hp0.ne']
  have hb6 : (6:ℝ) ≤ b := by
    exact_mod_cast Nat.le_of_dvd H.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.1
  have hC : 0.694 ≤ 0.041*log p := by linarith only [hp17]
  by_contra! hbad
  have hF : ((t:ℝ)-u)*log 3 ≤ 2*(L*b/2-1/64)*u*log p := by
    linarith only [he,mul_le_mul_of_nonneg_right hbad hp0.le,
      mul_le_mul_of_nonneg_right hp32 (Nat.cast_nonneg (α:=ℝ) u)]
  rcases le_total (10000*(b:ℝ)*u) (d:ℝ) with hhigh|hlow
  · apply smRectGain90 H hca 0.63 b 0.041 E (L*b/2-1/64) 10000 3.7
      (by norm_num) (by norm_num) le_rfl (by linarith only [hb6]) (by norm_num)
      hhigh hC hlog hF (by norm_num) (by linarith only [hb6])
    linarith only [hcost,hb6,mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hb6)]
  · have hd0 : 5 ≤ d := H.2.2.2.2.2.2.2.2.1
    have hbu : (b:ℝ)*u < 26460 := by exact_mod_cast (smCut89 H hca hmax).1
    have hdp : (d:ℝ) ≤ 2^28 := by linarith only [hbu,hlow]
    have hh := log_le_log (show (0:ℝ)<d by exact_mod_cast (show 0<d by omega)) hdp
    rw [Real.log_pow] at hh
    push_cast at hh
    have hE : log d ≤ 1.15*log p := by linarith only [hh,log_two_lt_d9,hp17]
    apply smRect90 H hca 0.63 b 0.041 1.15 (L*b/2-1/64) 30
      (by norm_num) (by norm_num) le_rfl (by linarith only [hb6]) (by norm_num)
      (hdeep hw') hC hE hF (by linarith only [hb6])
    linarith only [hb6,mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) b)]

/-- Preliminary bound to reduce the w interval. -/
theorem smFirst90 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32)
    {w : ℝ} (he : w*log p = (t:ℝ)*log 3) (hw : 300 ≤ w) :
    0.245*b*u < w := by
  have hp17 := (smCore90 H hca hmax).1
  have hd0 : 5 ≤ d := H.2.2.2.2.2.2.2.2.1
  have hd : (d:ℝ) < 6800000000000 := by exact_mod_cast (smCut89 H hca hmax).2.2.1
  have hdp : (d:ℝ) ≤ 2^43 := by linarith only [hd]
  have hh := log_le_log (show (0:ℝ)<d by exact_mod_cast (show 0<d by omega)) hdp
  rw [Real.log_pow] at hh
  push_cast at hh
  have h37 := log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤3.7)
  have hE : log d ≤ 1.7*log p + log 3.7 := by
    linarith only [hh,log_two_lt_d9,hp17,h37,Cubic850.Dir23.logThree.1]
  exact smRatio90 H hca hmax he hw 0.245 1.7 (by norm_num) hE (by norm_num)

end Stage90
#print axioms Stage90.smRatio90
#print axioms Stage90.smFirst90
