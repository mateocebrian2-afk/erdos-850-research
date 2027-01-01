import Local80
import Box79

namespace Stage80
open Cubic850 Stage77 Stage78 Stage79 Real
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 5500

/-- Either a direct bound on p or the external statement suffices. -/
def scope80 (p : ℕ) : Prop := p ≤ 3^5000 ∨ MatveevQThree78

/-- The direct binary determinant gives the required degree estimate
    throughout the bounded prime range without Matveev. -/
theorem localHeight80 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hp : p ≤ 3^5000) :
    (t:ℝ)*log 3 < 1642*log p ∧ u≤1499 ∧ d<690000000000000 ∧
    (d:ℝ)<396680000000*u := by
  obtain ⟨ht,hd⟩ := localCoarse80 h hpmin hca hp
  have H := product79 h hpmin hca
  have hp0 : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hpL := primeLog79 hpmin
  have hp1 : 0<log p := by linarith only [hpL]
  have hP := log_le_log hp0 (show (p:ℝ)≤3^5000 by exact_mod_cast hp)
  rw [Real.log_pow] at hP
  push_cast at hP
  have hlog : log p ≤ 5500 := by linarith only [hP,logThreeUpper78]
  have ht' : (t:ℝ) ≤ 8210000 := by
    apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<3))
    linarith only [ht,hP]
  have hbu : (b:ℝ)*u < 8999 := by
    apply lt_of_mul_lt_mul_right _ hp1.le
    linarith only [H,ht,hp1]
  obtain ⟨hb,hu0,hd0⟩ : 6≤b ∧ 0<u ∧ 0<d := by
    obtain ⟨_,_,_,_,_,_,h6,hb,hd,_,hu,_⟩ := h
    exact ⟨Nat.le_of_dvd hb h6,by omega,by omega⟩
  have hu : u≤1499 := by
    have H' := Nat.mul_le_mul_right u hb
    have hbu' : b*u<8999 := by exact_mod_cast hbu
    omega
  have hu' : (u:ℝ)≤1499 := by exact_mod_cast hu
  have height := variableAll79 h hca hpL
  have step {C : ℝ} (hc : 29≤C) (hL : log ((d:ℝ)*log p)≤C) :
      (d:ℝ)<25*C^2*u*8210000 := by
    have hh := max_le hc hL
    have hh' : 0 ≤ max 29 (log ((d:ℝ)*log p)) := le_trans (by norm_num) (le_max_left _ _)
    apply height.trans_le
    gcongr
  have hL : log ((d:ℝ)*log p) ≤ 44.5 := by
    have H' := log_le_log (show (0:ℝ)<(d:ℝ)*log p by positivity)
      (show (d:ℝ)*log p ≤ 2^64 from (mul_le_mul hd.le hlog hp1.le (by norm_num)).trans (by norm_num))
    rw [Real.log_pow] at H'
    push_cast at H'
    linarith only [H',log_two_lt_d9]
  have hD : (d:ℝ)<690000000000000 := by
    linarith only [step (by norm_num) hL,hu']
  have hL' : log ((d:ℝ)*log p) ≤ 43 := by
    have H' := log_le_log (show (0:ℝ)<(d:ℝ)*log p by positivity)
      (show (d:ℝ)*log p ≤ 2^62 from (mul_le_mul hD.le hlog hp1.le (by norm_num)).trans (by norm_num))
    rw [Real.log_pow] at H'
    push_cast at H'
    linarith only [H',log_two_lt_d9]
  exact ⟨ht,hu,by exact_mod_cast hD,by
    linarith only [step (by norm_num) hL',Nat.cast_nonneg (α:=ℝ) u]⟩

theorem starting80 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : scope80 p) :
    (t:ℝ)*log 3 < 1642*log p ∧ u≤1499 ∧ d<690000000000000 ∧
    (d:ℝ)<460000000000*u ∧ (u≤15 → d<396680000000*u) := by
  rcases hm with hp|hm
  · obtain ⟨ht,hu,hd,hdu⟩ := localHeight80 h hpmin hca hp
    exact ⟨ht,hu,hd,by linarith only [hdu,Nat.cast_nonneg (α:=ℝ) u],fun _ => by exact_mod_cast hdu⟩
  have ht := window79 h hpmin hca hm
  obtain ⟨_,_,hu,hd,_⟩ := box79 h hpmin hca hm
  refine ⟨ht,hu,hd,?_,fun h15 => degreeUpper78 h hpmin hca h15 hm⟩
  have H := (anyDegree78 h hpmin hca hm).2
  have hu0 : 0 < (u:ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hh,_⟩ := h
    exact_mod_cast (show 0<u by omega)
  have huR : (u:ℝ)≤1499 := by exact_mod_cast hu
  have hl := log_le_sub_one_of_pos (show 0<(u:ℝ)/(3*2^9) by positivity)
  rw [Real.log_div hu0.ne' (by norm_num),Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow] at hl
  push_cast at hl
  have hlog : log u < 7.4 := by linarith only [hl,huR,logThreeUpper78,log_two_lt_d9]
  linarith only [H,mul_lt_mul_of_pos_left hlog hu0]

end Stage80
#print axioms Stage80.localHeight80
#print axioms Stage80.starting80
