import SmRect90
import SmTen90
import SmPlans90
import Prime90

namespace Stage90
open Cubic850 Stage89 Real
set_option maxHeartbeats 2400000

/-- Inputs shared by both passes through the signed rectangle. -/
theorem smCore90 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32) :
    let w := (t:ℝ)*log 3/log p
    17 ≤ log p ∧ log p ≤ 32*log 3 ∧ w*log p=(t:ℝ)*log 3 ∧
    2*(b:ℝ) ≤ w ∧ w < 1260 ∧ 15*w ≤ t ∧ (t:ℝ) ≤ 32*w ∧
    (d:ℝ) < 28900*u*(max t 300:ℕ) ∧
    (w < 300 → b*u < 3000) ∧
    (300 ≤ w → 30*(b:ℝ)*u ≤ d) := by
  let w := (t:ℝ)*log 3/log p
  obtain ⟨hbw,hw6250,_,h32,_,_,_,_,hl⟩ := smBase89 H hca hmax
  have hw := (smallBounds89 H hca hmax).1
  have hpp := H.1
  have hp0 := log_pos (show (1:ℝ)<p by exact_mod_cast hpp.one_lt)
  have he : w*log p = (t:ℝ)*log 3 := div_mul_cancel₀ _ hp0.ne'
  have hp17 := logFloor17_90 H hw6250 he
  have hp32 : log p ≤ 32*log 3 := by
    have hh := log_le_log (show (0:ℝ)<p by exact_mod_cast hpp.pos)
      (show (p:ℝ)≤3^32 by exact_mod_cast hmax)
    rw [Real.log_pow] at hh
    push_cast at hh
    exact hh
  have hw0 : 0≤w := le_trans (by positivity) hbw
  have ht15 : 15*w ≤ t := by
    apply le_of_mul_le_mul_right _ (show 0<log 3 by positivity)
    linarith only [he,mul_le_mul_of_nonneg_right
      (show 15*log 3≤log p by linarith only [hp17,Cubic850.Dir23.logThree.2]) hw0]
  have hbu : (b:ℝ)*u < 15*w := by
    rcases lt_or_ge u 30 with hu|hu
    · have hB : 0<b := H.2.2.2.2.2.2.2.1
      linarith only [hbw,mul_lt_mul_of_pos_left (show (u:ℝ)<30 by exact_mod_cast hu)
        (show 0<(b:ℝ) by positivity)]
    · linarith only [smTen90 H hca hmax (by linarith only [hp17]) hu,hw0]
  refine ⟨hp17,hp32,he,hbw,hw,ht15,h32,?_,?_,?_⟩
  · have hd0 : 5 ≤ d := H.2.2.2.2.2.2.2.2.1
    have hd : (d:ℝ) < 6800000000000 := by exact_mod_cast (smCut89 H hca hmax).2.2.1
    have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
    have hdp : (d:ℝ)*log p ≤ 2^48 := by
      have hp36 : log p ≤ 36 := by linarith only [hp32,Cubic850.Dir23.logThree.2]
      linarith only [mul_le_mul hd.le hp36 hp0.le (by norm_num)]
    have hh := log_le_log (show (0:ℝ)<d*log p by positivity) hdp
    rw [Real.log_pow] at hh
    push_cast at hh
    have hY : max 29 (log ((d:ℝ)*log p)) ≤ 34 :=
      max_le (by norm_num) (by linarith only [hh,log_two_lt_d9])
    have hY2 := pow_le_pow_left₀ (le_trans (by norm_num : (0:ℝ)≤29) (le_max_left _ _)) hY 2
    have hraw := variableRaw89 H hca (le_max_left t 300) (le_max_right t 300)
      (by linarith only [hp17])
    linarith only [hraw,mul_le_mul_of_nonneg_right hY2
      (show 0≤(u:ℝ)*(max t 300:ℕ) by positivity)]
  · intro h
    rcases lt_or_ge u 30 with hu|hu
    · rcases lt_or_ge b 60 with hb|hb
      · exact lt_of_le_of_lt (Nat.mul_le_mul hb.le hu.le) (by decide)
      · exact_mod_cast (show (b:ℝ)*u < 3000 by linarith only [h,smProduct60_89 H hca hmax hb])
    · exact_mod_cast (show (b:ℝ)*u < 3000 by
        linarith only [h,smTen90 H hca hmax (by linarith only [hp17]) hu])
  · intro h
    have hb := hl _ (by norm_num) (sm300v15_90 t w h hw.le ht15)
    linarith only [hb,hbu,hw0]

end Stage90
#print axioms Stage90.smCore90
