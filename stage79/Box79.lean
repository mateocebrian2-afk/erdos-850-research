import Main79
import Close79
import Box78

namespace Stage79
open Cubic850 Stage78 Real
set_option maxHeartbeats 2400000

/-- All analytic inputs other than the external Matveev statement have
    been eliminated from this form of the conditional bound. -/
theorem window79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : MatveevQThree78) :
    (t:ℝ)*log 3 < 1642*log p := by
  have H := product79 h hpmin hca
  have ht := uSmall79 h hpmin hca
  have hpl := primeLog79 hpmin
  have hpl0 : 0<log p := by linarith only [hpl]
  have ht0 : 0 < (t:ℝ)*log 3 := lt_of_le_of_lt (by positivity) ht
  exact (close79 h hpmin hca hm (by linarith only [H,ht0])).1

theorem binaryBox79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : MatveevQThree78) :
    b ≤ 588 := by
  by_contra! hbig
  have hp0 : 0<log p := by linarith only [primeLog79 hpmin]
  have hb : (594:ℝ)≤b := by
    obtain ⟨_,_,_,_,_,_,h6,_⟩ := h
    exact_mod_cast (show 594≤b by omega)
  have H := productBroad79 h hpmin hca (by omega)
  have hhi := window79 h hpmin hca hm
  have hcap : (b:ℝ)*u < 4.014*1642 := by
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [H,hhi]
  have hu : u≤15 := by
    have H' := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) u)
    exact_mod_cast (show (u:ℝ)≤15 by linarith only [H',hcap])
  obtain ⟨hbu,ht⟩ := box78 h hpmin hca hu hm
  have hcut : cutoff78 u ≤ 1248 := by unfold cutoff78; split_ifs <;> omega
  have h3 := log_lt_log (show (0:ℝ)<3^t by positivity)
    (show (3:ℝ)^t < (p:ℝ)^(cutoff78 u) by exact_mod_cast ht)
  rw [Real.log_pow,Real.log_pow] at h3
  have hc := mul_le_mul_of_nonneg_right (show (cutoff78 u:ℝ) ≤ 1248 by exact_mod_cast hcut) hp0.le
  have hcap' : (b:ℝ)*u < 4.014*1248 := by
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [H,h3,hc]
  have hu' : u<9 := by
    have H' := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) u)
    exact_mod_cast (show (u:ℝ)<9 by linarith only [H',hcap'])
  obtain ⟨_,_,_,_,_,_,h6,_,_,_,_,⟨k,hk⟩,_⟩ := h
  unfold cutoff78 at hbu
  split_ifs at hbu <;> omega

theorem box79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : MatveevQThree78) :
    b ≤ 588 ∧ b*u ≤ 8994 ∧ u ≤ 1499 ∧ d < 690000000000000 ∧
    (12≤b → b*u ≤ 7632 ∧ u≤635) ∧
    ∃ k : ℕ, 0<k ∧ t-u=Nat.gcd (t-u) (p-1)*k ∧ Nat.Coprime k u ∧ b*k≤816 := by
  have hp0 : 0<log p := by linarith only [primeLog79 hpmin]
  have hhi := window79 h hpmin hca hm
  have hdegree := (anyDegree78 h hpmin hca hm).2
  have H := product79 h hpmin hca
  have ht := productTwelve79 h hpmin hca
  have hb' := binaryBox79 h hpmin hca hm
  obtain ⟨k,hk,hg,hc,hbound⟩ := quotient79 h hpmin hca
  obtain ⟨_,_,_,_,_,_,h6,hb,_,_,hu,ho,_⟩ := h
  have hbu : b*u < 8999 := by
    have H' : (b:ℝ)*u < 8999 := by
      apply lt_of_mul_lt_mul_right _ hp0.le
      linarith only [H,hhi,hp0]
    exact_mod_cast H'
  have h6u : 6 ∣ b*u := dvd_mul_of_dvd_left h6 u
  have H6 := Nat.mul_le_mul_right u (Nat.le_of_dvd hb h6)
  have hu' : u ≤ 1499 := by omega
  refine ⟨hb',by omega,hu',?_,?_,k,hk,hg,hc,?_⟩
  · have hu0 : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
    have huR : (u:ℝ)≤1499 := by exact_mod_cast hu'
    have hlog : log u < 7.4 := by
      have hh := log_le_sub_one_of_pos (show 0<(u:ℝ)/(3*2^9) by positivity)
      rw [Real.log_div hu0.ne' (by norm_num),Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow] at hh
      push_cast at hh
      linarith only [hh,huR,logThreeUpper78,log_two_lt_d9]
    exact_mod_cast (show (d:ℝ)<690000000000000 by
      linarith only [hdegree,huR,mul_lt_mul_of_pos_left hlog hu0])
  · intro hb12
    have hbu' : b*u < 7636 := by
      have H' : (b:ℝ)*u < 7636 := by
        apply lt_of_mul_lt_mul_right _ hp0.le
        linarith only [ht hb12,hhi,hp0]
      exact_mod_cast H'
    have H12 := Nat.mul_le_mul_right u hb12
    obtain ⟨j,hj⟩ := ho
    omega
  · have hbk : b*k < 821 := by
      have H' : (b:ℝ)*k < 821 := by
        apply lt_of_mul_lt_mul_right _ hp0.le
        linarith only [hbound,hhi]
      exact_mod_cast H'
    have h6k : 6 ∣ b*k := dvd_mul_of_dvd_left h6 k
    omega

end Stage79

#print axioms Stage79.window79
#print axioms Stage79.binaryBox79
#print axioms Stage79.box79
