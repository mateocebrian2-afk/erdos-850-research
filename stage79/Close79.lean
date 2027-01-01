import Bootstrap79
import Plan76

namespace Stage79
open Real Cubic850 Stage77 Stage78 Stage76
set_option maxHeartbeats 0
set_option exponentiation.threshold 6500

/- Three exact certificates from the rationalPlan76 criterion.
   The first interval uses the smaller multiplier obtained after
   proving w < 1650. The remaining two use only w < 2146. -/
private theorem interval1642 (t : ℕ) (w : ℝ) (hw : 1642≤w) (hw' : w≤1650) (htw : 31*w≤t) :
    feasible76 t w 460000000001 := by
  refine rationalPlan76 t 53 33 960 1642 1650 6165 2130 w 460000000001
    (5305417/100000) (166127/100000) (106577/100000) (14949/10000) (71409103/25000) (157612991250342637/500)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

private theorem interval1650 (t : ℕ) (w : ℝ) (hw : 1650≤w) (hw' : w≤1750) (htw : 31*w≤t) :
    feasible76 t w 464000000001 := by
  refine rationalPlan76 t 53 33 965 1650 1750 6178 2131 w 464000000001
    (5305389/100000) (166099/100000) (5303/5000) (14911/10000) (285612339/100000) (84295242500181671/250)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

private theorem interval1750 (t : ℕ) (w : ℝ) (hw : 1750≤w) (hw' : w≤2146) (htw : 31*w≤t) :
    feasible76 t w 464000000001 := by
  refine rationalPlan76 t 55 34 986 1750 2146 6217 2142 w 464000000001
    (5505477/100000) (167343/100000) (53459/50000) (4696/3125) (307620641/100000) (104144242620224449/250)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

/-- For the sharper rectangle with factor 6, the threshold of the
    determinant estimate can be lowered twice. -/
theorem close79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : MatveevQThree78)
    (hrectangle : (b:ℝ)*u*log p < 6*((t:ℝ)*log 3)) :
    (t:ℝ)*log 3 < 1642*log p ∧ b*u<9852 ∧ u<1642 ∧ d<754800000000000 := by
  obtain ⟨w,_,htw,he,_⟩ := window77 h hpmin hca
  have hdegree := (anyDegree78 h hpmin hca hm).2
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast (show 1<p by omega))
  obtain ⟨hb,hu⟩ : 6≤b ∧ 3≤u := by
    obtain ⟨_,_,_,_,_,_,h6,hb,_,_,hu,_⟩ := h
    exact ⟨Nat.le_of_dvd hb h6,hu⟩
  have hu0 : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  have hbu : (b:ℝ)*u < 6*w := by
    apply lt_of_mul_lt_mul_right _ hpl.le
    rw [mul_assoc (6:ℝ) w, he]
    exact hrectangle
  have huw : (u:ℝ)<w := by
    linarith only [hbu,mul_le_mul_of_nonneg_right (show (6:ℝ)≤b by exact_mod_cast hb) hu0.le]
  have hw0 : 0<w := hu0.trans huw
  have hcoarse := (bootstrapSharp79 h hpmin hca hm (by
    linarith only [hrectangle,he,mul_pos hw0 hpl])).1
  have hhi : w < 2146 := by
    apply lt_of_mul_lt_mul_right _ hpl.le
    rwa [he]
  have hl : log u < 7.7 := by
    have H := log_le_sub_one_of_pos (show 0<(u:ℝ)/2^11 by positivity)
    rw [Real.log_div hu0.ne' (by norm_num),Real.log_pow] at H
    push_cast at H
    linarith only [H,huw,hhi,log_two_lt_d9]
  have hd : (d:ℝ) < 464000000000*u := by
    linarith only [hdegree,hu0,mul_lt_mul_of_pos_left hl hu0]
  have hw1 : w < 1650 := by
    by_contra! hcut
    have P : feasible76 t w 464000000001 := by
      rcases le_total w 1750 with hs|hs
      · exact interval1650 t w hcut hs htw
      · exact interval1750 t w hs hhi.le htw
    have hforce := (forced78 h hpmin hca hw0 he (by norm_num) P).2
    linarith only [hforce,hd,huw,hw0]
  have hl' : log u < 7.412 := by
    have H := log_le_sub_one_of_pos (show 0<(u:ℝ)/(3*2^9) by positivity)
    rw [Real.log_div hu0.ne' (by norm_num),Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow] at H
    push_cast at H
    linarith only [H,huw,hw1,logThreeUpper78,log_two_lt_d9]
  have hd' : (d:ℝ) < 459951000000*u := by
    linarith only [hdegree,hu0,mul_lt_mul_of_pos_left hl' hu0]
  have hw' : w < 1642 := by
    by_contra! hcut
    have P := interval1642 t w hcut hw1.le htw
    have hforce := (forced78 h hpmin hca hw0 he (by norm_num) P).2
    linarith only [hforce,hd',huw,hw0]
  have hu' : u<1642 := by exact_mod_cast huw.trans hw'
  have huR : (u:ℝ)≤1641 := by exact_mod_cast (show u≤1641 by omega)
  refine ⟨by rw [←he]; exact mul_lt_mul_of_pos_right hw' hpl,?_,hu',?_⟩
  · exact_mod_cast (show (b:ℝ)*u < 9852 by linarith only [hbu,hw'])
  · exact_mod_cast (show (d:ℝ)<754800000000000 by linarith only [hd',huR])

end Stage79

#print axioms Stage79.close79
