import Compare79

namespace Stage79
open Cubic850 Stage77 Stage78 Real
set_option maxHeartbeats 1500000

private theorem seventh79 {x : ℝ} (hx : 28.5 ≤ x) :
    25*(1.14*x)^2*(1.33*x)^2*(2*x^3) < exp x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hbase : x*2/57 ≤ exp ((x-28.5)/7) := by
    linarith only [hx,Real.add_one_le_exp ((x-28.5)/7)]
  have he : (2.718:ℝ)^28*1.5*(x*2/57)^7 ≤ exp x := by
    have he1 : (2.718:ℝ) ≤ exp 1 := by linarith only [Real.exp_one_gt_d9]
    have he2 : (1.5:ℝ) ≤ exp 0.5 := by linarith only [Real.add_one_le_exp 0.5]
    have H := mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) he1 28) he2 (by norm_num) (by positivity))
      (pow_le_pow_left₀ (by positivity) hbase 7) (by positivity) (by positivity)
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add] at H
    push_cast at H
    rwa [show (28:ℝ)*1+0.5+7*((x-28.5)/7)=x by ring] at H
  linarith only [he,show 0<x^7 by positivity]

/-- With the mixed u·t height bound, d has a uniform logarithmic gap from p. -/
theorem ratio79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (huw : (u:ℝ)*log p < (t:ℝ)*log 3)
    (hd : (d:ℝ) < 25*(max 29 (log ((d:ℝ)*log p)))^2 * (u:ℝ)*t) :
    log d < 0.83*log p := by
  by_contra! hbad
  obtain ⟨w,he,hw,hh⟩ := logSquare78 h hpmin hca
  let x := log d
  have hd0 : (0:ℝ)<d := by
    obtain ⟨_,_,_,_,_,_,_,_,hd',_⟩ := h
    exact_mod_cast (show 0<d by omega)
  have hp := primeLog79 hpmin
  have hp0 : 0 < log p := by linarith only [hp]
  have hx : 28.5 ≤ x := by unfold x; linarith only [hp,hbad]
  have hx0 : 0 < x := by linarith only [hx]
  have hxp : log p ≤ 1.21*x := by unfold x; linarith only [hp,hbad]
  have hw0 : 0 ≤ w := le_trans (by positivity) hw
  have hwx : w < (1.33*x)^2 := by
    rcases hh with H|H
    · have h28 : (28:ℝ) < 1.33*x := by linarith only [hx]
      linarith only [H,pow_lt_pow_left₀ h28 (by norm_num) (by decide : (2:ℕ)≠0)]
    · apply H.trans_le
      change ((x+3)/0.835)^2 ≤ (1.33*x)^2
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by norm_num)).mpr (by linarith only [hx])) _
  have hu : (u:ℝ) ≤ (1.33*x)^2 := by
    rw [←he] at huw
    exact (lt_of_mul_lt_mul_right huw hp0.le).le.trans hwx.le
  have ht : (t:ℝ) ≤ 2*x^3 := by
    linarith only [he,mul_le_mul_of_nonneg_left hxp hw0,
      mul_lt_mul_of_pos_right hwx hx0,show 0<x^3 by positivity,
      mul_le_mul_of_nonneg_left log3Low67 (Nat.cast_nonneg (α:=ℝ) t)]
  have hL : max 29 (log ((d:ℝ)*log p)) ≤ 1.14*x := by
    apply max_le (by linarith only [hx])
    rw [Real.log_mul hd0.ne' hp0.ne']
    change x + log (log p) ≤ 1.14*x
    have H := log_le_sub_one_of_pos (show 0<log p/2^5 by positivity)
    rw [Real.log_div hp0.ne' (by norm_num),Real.log_pow] at H
    push_cast at H
    linarith only [hx,hxp,H,Real.log_two_lt_d9]
  have htop : 25*(max 29 (log ((d:ℝ)*log p)))^2 * (u:ℝ)*t ≤
      25*(1.14*x)^2*(1.33*x)^2*(2*x^3) := by
    gcongr
  have heX := seventh79 hx
  unfold x at heX
  rw [exp_log hd0] at heX
  exact (not_lt_of_ge htop) (heX.trans hd)

end Stage79
#print axioms Stage79.ratio79
