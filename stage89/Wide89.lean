import Large89
import InvFive89
import SmProduct89

namespace Stage89
open Real Cubic850 Stage77 Stage78 Stage79 Stage80
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000

/-- Two iterations suffice to make the upper bound smaller than 5.41 b. -/
theorem wide89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu : 9 ≤ u) : b < 500 := by
  by_contra! hb
  obtain ⟨w,_,_,he,_⟩ := window77 H hpmin hca
  have h27 : u ≤ 27 := by
    have := (Nat.mul_le_mul_right u hb).trans_lt ((largeBox89 H hpmin hca).2.2.2.2 hb)
    omega
  have h49 := fixed89 H hpmin hca h27 (by decide : 46 ≤ 49) (by norm_num)
  norm_num at h49
  have hw : w < 2809 := by linarith only [cap89 H hpmin hca he (by norm_num) h49]
  have hprod := productBroad79 H hpmin hca hb
  rw [←he] at hprod
  have hp0 : 0 < log p := by linarith only [primeLog79 hpmin]
  have h22 : u ≤ 22 := by
    have hbu := lt_of_mul_lt_mul_right (show (b:ℝ)*u*log p < 4.014*w*log p by
      linarith only [hprod]) hp0.le
    have h500 : (500:ℝ) ≤ b := by exact_mod_cast hb
    have hh : (u:ℝ) < 23 := by
      linarith only [hw,hbu,mul_le_mul_of_nonneg_right h500 (Nat.cast_nonneg (α:=ℝ) u)]
    have : u < 23 := by exact_mod_cast hh
    omega
  have h48 := fixed89 H hpmin hca h22 (by decide : 46 ≤ 48) (by norm_num)
  norm_num at h48
  have hf := five89 H hpmin hca hb hu he
  linarith only [cap89 H hpmin hca he (by norm_num) h48,hf,
    show (500:ℝ) ≤ b by exact_mod_cast hb]

private theorem extraPlan89 (t : ℕ) (w : ℝ) (hw : 840≤w) (hw' : w≤1260) (htw : 9*w≤t) :
    feasible80 t w 18000001 := by
  refine rationalPlan80 t 34 21 182 840 1260 4257 1741 9 w 18000001
    (1037/25) (521349/12500) (180587/100000) (13019/12500) (77189/50000)
    (122034701/100000) (204785669377/20)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem smallWide89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hca : c < a) (hmax : p ≤ 3^32) :
    b < 420 := by
  by_contra! hb
  let w := (t:ℝ)*log 3/log p
  obtain ⟨hbw,_,h9t,h32,_,_,_,hv,hl⟩ := smBase89 H hca hmax
  have hw : w < 1260 := (smallBounds89 H hca hmax).1
  have hb' : (420:ℝ) ≤ b := by exact_mod_cast hb
  have hw' : 840 ≤ w := by linarith only [hb',hbw]
  have ht300 : 300 ≤ t := by exact_mod_cast (show (300:ℝ) ≤ t by linarith only [hw',h9t])
  have hpu := smProduct60_89 H hca hmax (by omega)
  have hu : (u:ℝ) ≤ 14 := by
    linarith only [hw,hpu,mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α:=ℝ) u)]
  have hdet := hl _ (by norm_num) (extraPlan89 t w hw' hw.le h9t)
  linarith only [hw',hdet,hv ht300,h32,
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) t)]

end Stage89
#print axioms Stage89.wide89
#print axioms Stage89.smallWide89
