import AnyDegree78
import Growth78

namespace Stage79
open Real Cubic850 Stage77 Stage78
set_option maxHeartbeats 2400000

/- The rectangle gives u < 3w. At v = √w we compare the logarithm of
   the exponential lower bound with an affine majorant for log(u C(u)).
   The two tangents below are taken at 48 and at 2^39. -/
private theorem logU {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u < 3*v^2) :
    log u < 3*log 3 + 8*log 2 + v/24 - 2 := by
  have H := log_lt_log hu huv
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at H
  have T := log_le_sub_one_of_pos (show 0<v/48 by positivity)
  rw [Real.log_div hv.ne' (by norm_num),
    show (48:ℝ)=3*2^4 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at T
  push_cast at H T
  linarith only [H,T]

private theorem solveV {u v : ℝ} (hu : 1<u) (hv : 0<v) (huv : u<3*v^2)
    (h : target78 v < u*(361000000000+13350000000*log u)) : v<46.32 := by
  let C := 361000000000+13350000000*log u
  have hu0 : 0<u := by linarith
  have hlu := log_pos hu
  have hC : 0<C := by unfold C; positivity
  have hlog := log_lt_log (show 0<target78 v by unfold target78; positivity) h
  rw [target78,log_exp,Real.log_mul hu0.ne' hC.ne'] at hlog
  have T := log_le_sub_one_of_pos (show 0<C/2^39 by positivity)
  rw [Real.log_div hC.ne' (by norm_num),Real.log_pow] at T
  push_cast at T
  unfold C at T
  linarith only [T,hlog,logU hu0 hv huv,log_two_lt_d9,logThreeUpper78]

/-- Analytic consequences of the rectangle inequality with no a priori
    upper bound on u. Both the rectangle estimate and the external
    logarithm theorem are explicit inputs. -/
theorem bootstrapSharp79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : MatveevQThree78)
    (hrectangle : (b:ℝ)*u*log p < 18*((t:ℝ)*log 3)) :
    (t:ℝ)*log 3 < 2146*log p ∧ b*u<38620 ∧ u<6437 ∧ d<3080000000000000 := by
  obtain ⟨w,hw,_,he,_⟩ := window77 h hpmin hca
  have hdegree := (anyDegree78 h hpmin hca hm).2
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast (show 1<p by omega))
  obtain ⟨hb,hu⟩ : 6≤b ∧ 3≤u := by
    obtain ⟨_,_,_,_,_,_,h6,hb,_,_,hu,_⟩ := h
    exact ⟨Nat.le_of_dvd hb h6,hu⟩
  have hu1 : (1:ℝ)<u := by exact_mod_cast (show 1<u by omega)
  have hu0 : (0:ℝ)<u := by linarith only [hu1]
  have hbu : (b:ℝ)*u < 18*w := by
    apply lt_of_mul_lt_mul_right _ hpl.le
    rw [mul_assoc (18:ℝ) w, he]
    exact hrectangle
  have huw : (u:ℝ)<3*w := by
    linarith only [hbu,mul_le_mul_of_nonneg_right (show (6:ℝ)≤b by exact_mod_cast hb) hu0.le]
  have hw0 : 0<w := by linarith only [huw,hu0]
  have huv : (u:ℝ)<3*(√w)^2 := by rwa [sq_sqrt hw0.le]
  have hv : √w < 46.32 := by
    rcases lt_or_ge w 784 with H|H
    · exact (sqrt_lt (by positivity) (by norm_num)).mpr (by linarith only [H])
    have hg := (growth78 h hpmin hca he H).2
    exact solveV hu1 (sqrt_pos.mpr hw0) huv (by linarith only [hg,hdegree,hw0])
  have hw' : w < 46.32^2 := by
    have H := pow_lt_pow_left₀ hv (sqrt_nonneg w) (by decide : (2:ℕ)≠0)
    rwa [sq_sqrt hw0.le] at H
  have hu' : (u:ℝ)<6437 := by linarith only [huw,hw']
  refine ⟨by rw [←he]; exact mul_lt_mul_of_pos_right (by linarith only [hw']) hpl,?_,
    by exact_mod_cast hu',?_⟩
  · exact_mod_cast (show (b:ℝ)*u < 38620 by linarith only [hbu,hw'])
  · have hl : log u < 8.78 := by
      linarith only [logU hu0 (sqrt_pos.mpr hw0) huv,hv,logThreeUpper78,log_two_lt_d9]
    have hD : (d:ℝ)<3080000000000000 := by
      linarith only [hdegree,hu',mul_lt_mul_of_pos_left hl hu0]
    exact_mod_cast hD

theorem bootstrap79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : MatveevQThree78)
    (hrectangle : (b:ℝ)*u*log p < 18*((t:ℝ)*log 3)) :
    u<6500 ∧ d<4000000000000000 := by
  obtain ⟨_,_,hu,hd⟩ := bootstrapSharp79 h hpmin hca hm hrectangle
  omega

end Stage79

#print axioms Stage79.bootstrapSharp79
#print axioms Stage79.bootstrap79
