import Growth78

namespace Stage79
open Real Cubic850 Stage77 Stage78
set_option maxHeartbeats 2400000

/- Cubic comparison for the final shift estimate. -/
private theorem budgetHalf79 : (30800000:ℝ) ≤ exp 17.25 := by
  rw [show (17.25:ℝ)=17+0.25 by norm_num,Real.exp_add]
  have he : (2.718:ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [show exp 17=(exp 1)^17 by simp]
  have h17 := pow_le_pow_left₀ (by norm_num) he.le 17
  apply le_trans _ (mul_le_mul_of_nonneg_right h17 (exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.25) 3) (by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem budgetCubic79 {x : ℝ} (hx : 34.5≤x) :
    670*(x*(1.10*x)^2) < 1.098*exp (x/2) := by
  have hx0 : 0<x := by linarith only [hx]
  have hbase : x*2/69 ≤ exp ((x-34.5)/6) := by
    linarith only [hx,Real.add_one_le_exp ((x-34.5)/6)]
  have he : 30800000*(x*2/69)^3 ≤ exp (x/2) := by
    have H := mul_le_mul budgetHalf79 (pow_le_pow_left₀ (by positivity) hbase 3)
      (by positivity) (exp_pos _).le
    rw [←Real.exp_nat_mul,←Real.exp_add] at H
    push_cast at H
    rwa [show (17.25:ℝ)+3*((x-34.5)/6)=x/2 by ring] at H
  linarith only [he,show 0<x^3 by positivity]

private theorem tangent79 {x : ℝ} (hx : 0 < x) : log x ≤ 5*log 2 + x/32 - 1 := by
  have H := log_le_sub_one_of_pos (show 0<x/2^5 by positivity)
  rw [Real.log_div hx.ne' (by norm_num),Real.log_pow] at H
  push_cast at H
  linarith only [H]

/-- Comparison of the lower bound in √w with the mixed upper bound for d.
    The same logarithmic tangent at 32 applies to 25, log p, and √w. -/
theorem budget79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hp : 34.5 ≤ log p)
    (huw : (u:ℝ)*log p < t*log 3)
    (hd : (d:ℝ) < 25*(max 29 (log ((d:ℝ)*log p)))^2 * (u:ℝ)*t)
    (hgap : log d < 0.83*log p) :
    (t:ℝ)*log 3 < (22.8+4.23*log (log p))^2*log p ∧
    (670*t)^2 < p ∧ (167*2^c)^2 < p := by
  obtain ⟨w,_,_,he,_⟩ := window77 h hpmin hca
  have hp0 : 0<log p := by linarith only [hp]
  have hpl : 1.38 ≤ log (log p) := by
    have H := log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ log p by linarith only [hp])
    rw [Real.log_pow] at H
    push_cast at H
    linarith only [H,Real.log_two_gt_d9]
  have hd0 : 0<(d:ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,_,hd',_⟩ := h
    exact_mod_cast (show 0<d by omega)
  rw [←he] at huw
  have hu : (u:ℝ)<w := lt_of_mul_lt_mul_right huw hp0.le
  have hw : 0<w := (Nat.cast_nonneg _).trans_lt hu
  have ht : (t:ℝ) ≤ w*log p := by
    linarith only [he,mul_le_mul_of_nonneg_left log3Low67
      (Nat.cast_nonneg (α:=ℝ) t), Nat.cast_nonneg (α:=ℝ) t]
  have hL : max 29 (log ((d:ℝ)*log p)) ≤ log p := by
    apply max_le (by linarith only [hp])
    rw [Real.log_mul hd0.ne' hp0.ne']
    linarith only [hgap,hp,tangent79 hp0,Real.log_two_lt_d9]
  have hv : √w < 22.8 + 4.23*log (log p) := by
    rcases lt_or_ge w 784 with H|H
    · have h28 : √w < 28 :=
        (sqrt_lt hw.le (by norm_num)).mpr (by linarith only [H])
      linarith only [h28,hpl]
    have hg := (growth78 h hpmin hca he H).2
    have hlo := log_lt_log (exp_pos _) (show exp (0.835*√w-3)<(d:ℝ) by
      unfold target78 at hg
      linarith only [hg,H])
    rw [log_exp] at hlo
    have hD : (d:ℝ) < 25*(log p)^2*w*(w*log p) := by
      apply hd.trans_le
      gcongr
    have hhi := log_lt_log hd0 hD
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hw.ne',
        Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul hw.ne' hp0.ne'] at hhi
    push_cast at hhi
    have H' := tangent79 (Real.sqrt_pos.mpr hw)
    rw [Real.log_sqrt hw.le] at H'
    linarith only [hlo,hhi,H',tangent79 (show (0:ℝ)<25 by norm_num),
      Real.log_two_lt_d9,hpl]
  have hwx := pow_lt_pow_left₀ hv (sqrt_nonneg w) (by decide : (2:ℕ)≠0)
  rw [sq_sqrt hw.le] at hwx
  refine ⟨he ▸ mul_lt_mul_of_pos_right hwx hp0,?_⟩
  have hb : 22.8+4.23*log (log p) ≤ 1.10*log p := by
    linarith only [hp,tangent79 hp0,Real.log_two_lt_d9]
  have hw' := hwx.trans_le (pow_le_pow_left₀ (by linarith only [hpl]) hb _)
  have htX : 670*(t:ℝ) < exp (log p/2) := by
    linarith only [he,budgetCubic79 hp,mul_lt_mul_of_pos_right hw' hp0,
      mul_le_mul_of_nonneg_left log3Low67 (Nat.cast_nonneg (α:=ℝ) t)]
  have hs : (670*t)^2 < p := by
    have H := pow_lt_pow_left₀ htX (by positivity) (by decide : (2:ℕ)≠0)
    rw [←Real.exp_nat_mul] at H
    push_cast at H
    rw [show (2:ℝ)*(log p/2)=log p by ring,
      Real.exp_log (by exact_mod_cast (show 0<p by omega))] at H
    exact_mod_cast H
  obtain ⟨hP,hq,h5,h11,ha,hc,h6,hb',hd',hr,hu',ho,htt,hx,hy⟩ := h
  have h2 := (extremosFuertes21 hP hq h5 h11 ha hc h6 hb' hd' hr hu' ho htt hx hy hca).1
  exact ⟨hs,(Nat.pow_le_pow_left (by omega : 167*2^c ≤ 670*t) 2).trans_lt hs⟩

end Stage79
#print axioms Stage79.budget79
