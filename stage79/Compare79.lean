import Growth78
import Envelope79

namespace Stage79
open Cubic850 Stage77 Stage78 Real
set_option maxHeartbeats 1500000

theorem primeLog79 {p : ℕ} (hpmin : 970000000000000 < p) : 34.5≤log p := by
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

private theorem loglog79 (x : ℝ) (hx : 34.5 ≤ x) : log x ≤ 0.12*x := by
  have hx0 : 0<x := by linarith
  have H := log_le_sub_one_of_pos (show 0<x/2^5 by positivity)
  rw [Real.log_div hx0.ne' (by norm_num),Real.log_pow] at H
  push_cast at H
  linarith only [hx,H,Real.log_two_lt_d9]

/-- Compare the two height bounds at the putative crossing d ≥ p. -/
theorem compare79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hdp : p≤d)
    (hhigh : (d:ℝ) < 25*(max 29 (log ((d:ℝ)*log p)))^2 * (u:ℝ)*t) : False := by
  obtain ⟨w,hw,_,he,_⟩ := window77 h hpmin hca
  let x := log d
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hxp : log p ≤ x := log_le_log hp0 (by exact_mod_cast hdp)
  have hpl := primeLog79 hpmin
  have hx := hpl.trans hxp
  have hx0 : 0<x := by linarith only [hx]
  have hw0 : 0≤w := le_trans (by positivity) hw
  have hv : √w < 1.31*x := by
    rcases lt_or_ge w 784 with H|H
    · have h28 : √w < 28 :=
        (sqrt_lt hw0 (by norm_num)).mpr (by linarith only [H])
      linarith only [h28,hx]
    have hg := (growth78 h hpmin hca he H).2
    have hlog := log_lt_log (exp_pos _) (show exp (0.835*√w-3)<(d:ℝ) by
      unfold target78 at hg
      linarith only [hg,H])
    rw [log_exp] at hlog
    change 0.835*√w-3 < x at hlog
    linarith only [hlog,hx]
  have hwx := pow_lt_pow_left₀ hv (sqrt_nonneg w) (by decide : (2:ℕ)≠0)
  rw [sq_sqrt hw0] at hwx
  have htX : (t:ℝ) ≤ 1.6*x^3 := by
    linarith only [he,mul_le_mul_of_nonneg_left hxp hw0,
      mul_lt_mul_of_pos_right hwx hx0,show 0<x^3 by positivity,
      mul_le_mul_of_nonneg_left log3Low67 (Nat.cast_nonneg (α:=ℝ) t)]
  have hp1 : 1<log p := by linarith only [hpl]
  have hL : max 29 (log ((d:ℝ)*log p)) ≤ 1.12*x := by
    apply max_le (by linarith only [hx])
    rw [Real.log_mul hd0.ne' (by linarith only [hp1])]
    change x + log (log p) ≤ 1.12*x
    linarith only [loglog79 _ hpl,hxp]
  have hu : (u:ℝ) ≤ t := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ht,_⟩ := h
    exact_mod_cast (show u≤t by omega)
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_trans (by norm_num : (0:ℝ)≤29) (le_max_left _ _)) hL 2)
    (show (0:ℝ)≤25 by norm_num)
  have htop := mul_le_mul (mul_le_mul hc (hu.trans htX) (by positivity) (by positivity))
      htX (by positivity) (by positivity)
  have heX := envelope79 hx
  unfold x at heX
  rw [exp_log hd0] at heX
  exact (not_lt_of_ge htop) (heX.trans hhigh)

end Stage79

#print axioms Stage79.primeLog79
#print axioms Stage79.compare79
