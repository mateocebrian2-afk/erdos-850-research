import SmCeil90

namespace Stage90
open Cubic850 Stage89 Real
set_option maxHeartbeats 2400000

private theorem logScale90 {D P : ℝ} (hd : 0<D) (hp : 17≤P) (h : D ≤ 3.7*2^32*P) :
    log D ≤ 1.48*P + log 3.7 := by
  have hp0 : 0<P := by linarith only [hp]
  have h17 : log 17 ≤ 2.87 := by
    have hh := log_le_log (by norm_num : (0:ℝ)<17^8)
      (by norm_num : (17:ℝ)^8 ≤ 2^33)
    rw [Real.log_pow,Real.log_pow] at hh
    push_cast at hh
    linarith only [hh,log_two_lt_d9]
  have hP : log P ≤ 0.17*P := by
    have hh := Real.log_le_sub_one_of_pos (show 0<P/17 by positivity)
    rw [Real.log_div hp0.ne' (by norm_num)] at hh
    linarith only [hh,hp,h17]
  have hh := log_le_log hd h
  rw [Real.log_mul (by positivity) hp0.ne',Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow] at hh
  push_cast at hh
  linarith only [hh,log_two_lt_d9,hP,hp]

/-- Keeping the dependence on log p in t gives a second, stronger
    product bound, now uniform for log p ≥ 17. -/
theorem smSecond90 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32)
    {w : ℝ} (he : w*log p = (t:ℝ)*log 3) (hw : 300 ≤ w) :
    0.275*b*u < w := by
  obtain ⟨hp17,_,_,_,_,ht15,_,hd,_⟩ := smCore90 H hca hmax
  have hw920 := smCeil90 H hca hmax
  have hp0 : 0<log p := by linarith only [hp17]
  rw [←he,mul_div_cancel_right₀ _ hp0.ne'] at ht15 hw920
  have hfirst := smFirst90 H hca hmax he hw
  have hb6 : (6:ℝ) ≤ b := by
    exact_mod_cast Nat.le_of_dvd H.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.1
  have hu : (u:ℝ) ≤ 628 := by
    linarith only [hw920,hfirst,mul_le_mul_of_nonneg_right hb6 (Nat.cast_nonneg (α:=ℝ) u)]
  have ht300 : 300 ≤ t := by exact_mod_cast (show (300:ℝ)≤t by linarith only [hw,ht15])
  rw [max_eq_left ht300] at hd
  have h3 : 1.08 ≤ log 3 := by
    have hh := log_le_log (by norm_num : (0:ℝ)<2^11)
      (by norm_num : (2:ℝ)^11 ≤ 3^7)
    rw [Real.log_pow,Real.log_pow] at hh
    push_cast at hh
    linarith only [hh,log_two_gt_d9]
  have hdp : (d:ℝ) ≤ 3.7*2^32*log p := by
    linarith only [hd,he,hp17,mul_le_mul_of_nonneg_right hw920.le hp0.le,
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) t)]
  have hd0 : 5 ≤ d := H.2.2.2.2.2.2.2.2.1
  have hE := logScale90 (by exact_mod_cast (show 0<d by omega)) hp17 hdp
  exact smRatio90 H hca hmax he hw 0.275 1.48 (by norm_num) hE (by norm_num)

/-- Bounded-prime projection, simultaneously for every allowed b. -/
theorem smCut90 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32) :
    (t:ℝ)*log 3/log p < 920 ∧ b ≤ 456 ∧ t < 29440 ∧
    b*u ≤ 3342 ∧ u ≤ 557 ∧ d < 474000000000 := by
  let w := (t:ℝ)*log 3/log p
  obtain ⟨_,_,he,hbw,_,_,ht32,hd,hsmall,_⟩ := smCore90 H hca hmax
  have hw := smCeil90 H hca hmax
  have h6 : 6 ∣ b := H.2.2.2.2.2.2.1
  have hb6 := Nat.le_of_dvd H.2.2.2.2.2.2.2.1 h6
  have hb : b < 460 := by exact_mod_cast (show (b:ℝ) < 460 by linarith only [hw,hbw])
  have ht : t < 29440 := by exact_mod_cast (show (t:ℝ) < 29440 by linarith only [hw,ht32])
  have hbu : b*u ≤ 3342 := by
    rcases lt_or_ge w 300 with h|h
    · have := hsmall h
      omega
    · have hh := smSecond90 H hca hmax he h
      have h' : b*u < 3346 := by exact_mod_cast (show (b:ℝ)*u < 3346 by linarith only [hh,hw])
      have := dvd_mul_of_dvd_left h6 u
      omega
  have hu : u ≤ 557 := by
    have := Nat.mul_le_mul_right u hb6
    omega
  refine ⟨hw,by omega,ht,hbu,hu,?_⟩
  have hp := mul_le_mul (by exact_mod_cast hu : (u:ℝ)≤557)
    (by exact_mod_cast (show max t 300 ≤ 29440 by omega) : ((max t 300:ℕ):ℝ)≤29440)
    (by positivity) (by norm_num)
  exact_mod_cast (show (d:ℝ) < 474000000000 by linarith only [hd,hp])

end Stage90
#print axioms Stage90.smSecond90
#print axioms Stage90.smCut90
