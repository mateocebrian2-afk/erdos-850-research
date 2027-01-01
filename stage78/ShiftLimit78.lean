import AnyDegree78
import Growth78

namespace Stage78
open Real Cubic850 Stage77
set_option maxHeartbeats 2500000

private theorem logBudget78 : log 8750000000 < 22.9 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  rw [show (22.9:ℝ)=23+(-0.1) by norm_num,Real.exp_add]
  have he : (271828/100000:ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have he23 : exp 23=(exp 1)^23 := by simp
  rw [he23]
  have h23 := pow_lt_pow_left₀ he (by norm_num) (by decide : (23:ℕ)≠0)
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right h23 (exp_pos _))
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-0.1)) (by norm_num))
  norm_num

private theorem logFifty78 : log 50 < 3.92 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  rw [show (3.92:ℝ)=4+(-0.08) by norm_num,Real.exp_add]
  have he : (271828/100000:ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have he4 : exp 4=(exp 1)^4 := by simp
  rw [he4]
  have h4 := pow_lt_pow_left₀ he (by norm_num) (by decide : (4:ℕ)≠0)
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right h4 (exp_pos _))
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-0.08)) (by norm_num))
  norm_num

private theorem solveShift78 {v x : ℝ} (hv : 0<v) (hx : 34≤x)
    (h : target78 v < 8750000000*v^2*x^2) :
    v < 40+2.52*log x := by
  have hx0 : 0<x := by linarith only [hx]
  have hlg := log_lt_log (show 0<target78 v by unfold target78; positivity) h
  rw [target78,log_exp,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at hlg
  push_cast at hlg
  have htan := log_le_sub_one_of_pos (show 0<v/50 by positivity)
  rw [log_div hv.ne' (by norm_num)] at htan
  have hlx := log_pos (by linarith only [hx] : 1<x)
  linarith only [hlg,htan,logFifty78,logBudget78,hlx]

private theorem logHalf78 : log 34.5 < 3.55 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  rw [show (3.55:ℝ)=3+0.55 by norm_num,Real.exp_add]
  have he : (2.718:ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [show exp 3=(exp 1)^3 by simp]
  have h3 := pow_lt_pow_left₀ he (by norm_num) (by decide : (3:ℕ)≠0)
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right h3 (exp_pos _))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.55) 5) (by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem expHalf78 : (30800000:ℝ) ≤ exp 17.25 := by
  rw [show (17.25:ℝ)=17+0.25 by norm_num,Real.exp_add]
  have he : (2.718:ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [show exp 17=(exp 1)^17 by simp]
  have h17 := pow_le_pow_left₀ (by norm_num) he.le 17
  apply le_trans _ (mul_le_mul_of_nonneg_right h17 (exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.25) 3) (by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- At x ≥ 34.5, the two growth rates can be compared using the same
    cubic (x/34.5)^3. This leaves an explicit factor of 400. -/
theorem envelope78 {x : ℝ} (hx : 34.5≤x) :
    400*(x*(40+2.52*log x)^2) < 1.098*exp (x/2) := by
  have hx0 : 0<x := by linarith only [hx]
  have hlx := log_pos (by linarith only [hx] : 1<x)
  have htan := log_le_sub_one_of_pos (show 0<x/34.5 by positivity)
  rw [log_div hx0.ne' (by norm_num)] at htan
  rw [show x/34.5=x*2/69 by ring] at htan
  have hl : 40+2.52*log x ≤ 49*(x*2/69) := by
    linarith only [htan,hx,logHalf78]
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  have hbase : x*2/69 ≤ exp ((x-34.5)/6) := by
    linarith only [hx,Real.add_one_le_exp ((x-34.5)/6)]
  have he : 30800000*(x*2/69)^3 ≤ exp (x/2) := by
    have H := mul_le_mul expHalf78 (pow_le_pow_left₀ (by positivity) hbase 3)
      (by positivity) (exp_pos _).le
    rw [←Real.exp_nat_mul,←Real.exp_add] at H
    push_cast at H
    rwa [show (17.25:ℝ)+3*((x-34.5)/6)=x/2 by ring] at H
  linarith only [mul_le_mul_of_nonneg_left hs hx0.le,he,
    show 0<x^3 by positivity]

private theorem logPrime78 {p : ℕ} (hpmin : 970000000000000 < p) : 34.5≤log p := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have he : exp 1 < 2.7183 := by linarith [exp_one_lt_d9]
  have h : exp 69 ≤ (p:ℝ)^2 := by
    rw [show exp 69=(exp 1)^69 by simp]
    apply (pow_le_pow_left₀ (exp_pos _).le he.le _).trans
    apply (by norm_num : (2.7183:ℝ)^69 ≤ 970000000000000^2).trans
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hpmin.le) _
  have hh := (Real.le_log_iff_exp_le (by positivity)).mpr h
  rw [Real.log_pow] at hh
  push_cast at hh
  linarith only [hh]

/-- The extra variable x may dominate both log p and twice log t.
    This avoids requiring a preliminary comparison of p with u or t. -/
theorem shiftBudget78 {p q a b c d t u r : ℕ} {x w : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : MatveevQThree78)
    (hxp : log p ≤ x) (hxt : 2*log t ≤ x)
    (he : w*log p=(t:ℝ)*log 3) :
    w < (40+2.52*log x)^2 := by
  have hx := (logPrime78 hpmin).trans hxp
  have hx0 : 0<x := by linarith only [hx]
  have hlx := log_pos (by linarith only [hx] : 1<x)
  rcases lt_or_ge w 784 with hs|hs
  · nlinarith only [hs,hlx,sq_nonneg (log x)]
  have hw : 0<w := by linarith only [hs]
  have hg := (growth78 h hpmin hca he hs).2
  have hdegree := (anyDegree78 h hpmin hca hm).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hu,_,ht,_⟩ := h
  have hu0 : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  have htu : 2*(u:ℝ)<t := by exact_mod_cast ht
  have hlu := log_lt_log hu0 (by linarith only [htu,hu0] : (u:ℝ)<t)
  have hxH : 361000000000 + 13350000000*log u ≤ 17500000000*x := by
    linarith only [hlu,hxt,hx]
  have hut : 2*(u:ℝ) ≤ w*x := by
    linarith only [htu,he,mul_le_mul_of_nonneg_left hxp hw.le,
      mul_le_mul_of_nonneg_left (show 1≤log 3 by linarith only [log3Low67]) (Nat.cast_nonneg (α:=ℝ) t)]
  have hg' : target78 (√w) < 8750000000*(√w)^2*x^2 := by
    rw [sq_sqrt hw.le]
    linarith only [hg,hdegree,hw,mul_le_mul_of_nonneg_left hxH hu0.le,mul_le_mul_of_nonneg_right hut hx0.le]
  have hsv := solveShift78 (sqrt_pos_of_pos hw) (by linarith only [hx]) hg'
  rw [←sq_sqrt hw.le]
  exact pow_lt_pow_left₀ hsv (by positivity) (by decide)

/-- Every inverse solution satisfies the bounds below without any restriction
    on u other than those in Family850, subject to MatveevQThree78. -/
theorem shiftLimit78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : MatveevQThree78) :
    (400*t)^2 < p ∧ (t:ℝ)*log 3 < log p*(40+2.52*log (log p))^2 ∧
      2*(b:ℝ) < (40+2.52*log (log p))^2 := by
  obtain ⟨w,hw,_,he,_⟩ := window77 h hpmin hca
  let x := max (log p) (2*log t)
  have hxp : log p ≤ x := le_max_left _ _
  have hxt : 2*log t ≤ x := le_max_right _ _
  have hx := (logPrime78 hpmin).trans hxp
  have hpl : 0<log p := by linarith only [logPrime78 hpmin]
  have hw0 : 0≤w := le_trans (by positivity) hw
  have hwx := shiftBudget78 h hpmin hca hm hxp hxt he
  have htX : 400*(t:ℝ) < exp (x/2) := by
    linarith only [he,mul_le_mul_of_nonneg_left hxp hw0,envelope78 hx,
      mul_lt_mul_of_pos_left hwx (show 0<x by linarith only [hx]),
      mul_le_mul_of_nonneg_left log3Low67 (Nat.cast_nonneg (α:=ℝ) t)]
  have ht0 : (0:ℝ)<t := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ht,_⟩ := h
    exact_mod_cast (show 0<t by omega)
  have hlt : 2*log t < x := by
    linarith only [(log_lt_iff_lt_exp ht0).mpr (by linarith only [ht0,htX])]
  have heq : x = log p := by
    unfold x at hlt ⊢
    exact max_eq_left (lt_of_not_ge (fun hh => hlt.not_ge (max_le hh le_rfl))).le
  rw [heq] at htX hwx
  have hsq : (400*(t:ℝ))^2 < p := by
    apply (log_lt_log_iff (by positivity) (by exact_mod_cast (show 0<p by omega))).mp
    rw [Real.log_pow]
    push_cast
    linarith only [(log_lt_iff_lt_exp (by positivity)).mpr htX]
  exact ⟨by exact_mod_cast hsq,
    by rw [←he,mul_comm w]; exact mul_lt_mul_of_pos_left hwx hpl,
    hw.trans_lt hwx⟩

/-- The factor 400 absorbs the previous estimate 2^c ≤ 4(t−u). -/
theorem tinyBinary78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : MatveevQThree78) :
    (100*2^c)^2 < p := by
  have H := (shiftLimit78 h hpmin hca hm).1
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨h2,_,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 100*2^c ≤ 400*t) 2) H

end Stage78
#print axioms Stage78.tinyBinary78
#print axioms Stage78.envelope78
#print axioms Stage78.shiftBudget78
#print axioms Stage78.shiftLimit78
