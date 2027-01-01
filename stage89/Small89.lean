import SmBase89
import SmPlan89

namespace Stage89
open Cubic850 Real
set_option maxHeartbeats 1500000

/-- Four rational gap certificates imply w < 1260 for every odd u
    in the inverse orientation at primes p ≤ 3^32. -/
theorem smallBounds89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hca : c < a) (hmax : p ≤ 3^32) :
    (t:ℝ)*log 3/log p < 1260 ∧ b < 630 ∧ t < 40320 ∧ u < 20160 ∧
      d < 31000000000000 ∧ log d < 39 := by
  let w := (t:ℝ)*log 3/log p
  obtain ⟨hbw,hw6250,h9t,h32,_,hdlog,_,hv,hl⟩ := smBase89 H hca hmax
  have H' := H
  obtain ⟨_,_,_,_,_,_,_,hb,_,_,_,_,ht,_,_⟩ := H'
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hbw
  have ht' : 2*(u:ℝ)<t := by exact_mod_cast ht
  have hw : w < 1260 := by
    by_contra! h
    have ht300 : 300 ≤ t := by exact_mod_cast (show (300:ℝ)≤t by linarith only [h,h9t])
    have hd := hv ht300
    have hu : (u:ℝ) ≤ 16*w := by linarith only [ht',h32]
    have hprod := mul_le_mul hu h32 (by positivity) (by positivity)
    have hbound : (d:ℝ) < 20000000*w^2 := by linarith only [hprod,hd,sq_nonneg w]
    rcases le_total w 1400 with h1|h1
    · rcases le_total (t:ℝ) (16*w) with hl'|hl'
      · have hb := hl _ (by norm_num) (sm1260v9_89 t w h h1 h9t)
        have hu8 : (u:ℝ)≤8*w := by linarith only [ht',hl']
        have hp := mul_le_mul hu8 hl' (by positivity) (by positivity)
        linarith only [hd,hb,hp,mul_le_mul_of_nonneg_right h1 hw0.le,hw0]
      · have hb := hl _ (by norm_num) (sm1260v16_89 t w h h1 hl')
        linarith only [hb,hbound,mul_le_mul_of_nonneg_right h1 hw0.le]
    · rcases le_total w 1800 with h2|h2
      · have hb := hl _ (by norm_num) (sm1400v9_89 t w h1 h2 h9t)
        linarith only [hb,hbound,mul_le_mul_of_nonneg_right h2 hw0.le]
      · have hb := hl _ (by norm_num) (sm1800v9_89 t w h2 hw6250.le h9t)
        linarith only [hb,hbound,mul_le_mul_of_nonneg_right hw6250.le hw0.le]
  have hb' : b < 630 := by exact_mod_cast (show (b:ℝ)<630 by linarith only [hbw,hw])
  have ht40320 : t < 40320 := by exact_mod_cast (show (t:ℝ)<40320 by linarith only [h32,hw])
  refine ⟨hw,hb',ht40320,by omega,?_,hdlog⟩
  have hP : 1 ≤ log p := by
    have h5 : 5 ≤ p := H.2.2.1
    have hlog := log_le_log (by norm_num : (0:ℝ)<3)
      (by exact_mod_cast (show 3≤p by omega) : (3:ℝ)≤p)
    exact Cubic850.Dir23.logThree.1.trans hlog
  have hraw := variableRaw89 H hca (le_max_left t 300) (le_max_right t 300) hP
  have hlogP : log p ≤ 36 := by
    have hp : 0 < p := H.1.pos
    have he := log_le_log (by exact_mod_cast hp : (0:ℝ)<p)
      (by exact_mod_cast hmax : (p:ℝ)≤3^32)
    rw [Real.log_pow] at he
    push_cast at he
    linarith only [he,Cubic850.Dir23.logThree.2]
  have hd0 : (0:ℝ)<d := by
    have hd : 5≤d := H.2.2.2.2.2.2.2.2.1
    exact_mod_cast (show 0<d by omega)
  let Y := max 29 (log ((d:ℝ)*log p))
  change (d:ℝ)<25*Y^2*(u:ℝ)*(max t 300:ℕ) at hraw
  have hprod : (u:ℝ)*(max t 300:ℕ) ≤ 20160*40320 :=
    mul_le_mul (by exact_mod_cast (show u≤20160 by omega))
      (by exact_mod_cast (show max t 300≤40320 by omega)) (by positivity) (by norm_num)
  have hh : (d:ℝ)<20321280000*Y^2 := by
    linarith only [hraw,mul_le_mul_of_nonneg_left hprod (sq_nonneg Y)]
  have hY : Y<39 := smLog89 hP hlogP hd0
    (by change (d:ℝ)<500000000000*Y^2; linarith only [hh,sq_nonneg Y])
  have hY2 := pow_le_pow_left₀
    (show 0 ≤ Y from (by norm_num : (0:ℝ)≤29).trans (le_max_left _ _)) hY.le 2
  exact_mod_cast (show (d:ℝ)<31000000000000 by linarith only [hh,hY2])

theorem smallDegree89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hca : c < a) (hp : p ≤ 970000000000000) :
    log d < 39 :=
  (smallBounds89 H hca (hp.trans (by decide))).2.2.2.2.2

theorem smallTime89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hca : c < a) (hp : p ≤ 970000000000000) :
    t < 200000 :=
  (smallBounds89 H hca (hp.trans (by decide))).2.2.1.trans (by decide)

theorem small89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hca : c < a) (hb : 630 ≤ b) :
    970000000000000 < p := by
  by_contra! h
  exact hb.not_gt (smallBounds89 H hca (h.trans (by decide))).2.1

end Stage89
#print axioms Stage89.smallBounds89
#print axioms Stage89.smallDegree89
#print axioms Stage89.smallTime89
#print axioms Stage89.small89
