import SmRatio90

namespace Stage90
open Cubic850 Stage89 Real
set_option maxHeartbeats 2400000

/-- The lower degree estimates from the ternary determinant contradict the
    signed rectangle and the upper degree estimate on the whole tail. -/
theorem smCeil90 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32) :
    (t:ℝ)*log 3/log p < 920 := by
  let w := (t:ℝ)*log 3/log p
  obtain ⟨_,_,he,_,hw1260,ht15,ht32,hd,_⟩ := smCore90 H hca hmax
  have hl := (smBase89 H hca hmax).2.2.2.2.2.2.2.2
  have hb6 : (6:ℝ) ≤ b := by
    exact_mod_cast Nat.le_of_dvd H.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.1
  by_contra! h
  change 920 ≤ w at h
  have hw0 : 0 ≤ w := by linarith only [h]
  have hu : (u:ℝ) ≤ 0.681*w := by
    have hh := smFirst90 H hca hmax he (by linarith only [h])
    linarith only [h,hh,mul_le_mul_of_nonneg_right hb6 (Nat.cast_nonneg (α:=ℝ) u)]
  have ht300 : 300 ≤ t := by exact_mod_cast (show (300:ℝ)≤t by linarith only [h,ht15])
  rw [max_eq_left ht300] at hd
  have upper : (d:ℝ) < 19700*w*t := by
    linarith only [hd,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) t),
      mul_nonneg hw0 (Nat.cast_nonneg (α:=ℝ) t)]
  rcases le_total w 960 with h1|h1
  · rcases le_total (t:ℝ) (18*w) with h2|h2
    · have hL := hl _ (by norm_num) (sm920v15_90 t w h h1 ht15)
      linarith only [hL,upper,mul_le_mul_of_nonneg_right h1 hw0,
        mul_le_mul_of_nonneg_left h2 hw0,hw0]
    rcases le_total (t:ℝ) (24*w) with h3|h3
    · have hL := hl _ (by norm_num) (sm920v18_90 t w h h1 h2)
      linarith only [hL,upper,mul_le_mul_of_nonneg_right h1 hw0,
        mul_le_mul_of_nonneg_left h3 hw0,hw0]
    · have hL := hl _ (by norm_num) (sm920v24_90 t w h h1 h3)
      linarith only [hL,upper,mul_le_mul_of_nonneg_right h1 hw0,
        mul_le_mul_of_nonneg_left ht32 hw0,hw0]
  · rcases le_total w 1000 with h2|h2
    · have hL := hl _ (by norm_num) (sm960v15_90 t w h1 h2 ht15)
      linarith only [hL,upper,mul_le_mul_of_nonneg_right h2 hw0,
        mul_le_mul_of_nonneg_left ht32 hw0,hw0]
    · have hL := hl _ (by norm_num) (sm1000v15_90 t w h2 hw1260.le ht15)
      linarith only [hL,upper,mul_le_mul_of_nonneg_right hw1260.le hw0,
        mul_le_mul_of_nonneg_left ht32 hw0,hw0]

end Stage90
#print axioms Stage90.smCeil90
