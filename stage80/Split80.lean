import Box79

namespace Stage80
open Cubic850 Stage78 Stage79 Real
set_option maxHeartbeats 1500000

/-- At small t/w the height factor in the variable determinant is at most 42. -/
private theorem shortHeight80 {p q a b c d t u r : ℕ} {w : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hw : 0<w) (he : w*log p=(t:ℝ)*log 3)
    (hd : d<690000000000000) (ht : (t:ℝ)<1000*w) :
    (d:ℝ)<44100*u*t := by
  have hp := primeLog79 hpmin
  have hp0 : 0 < log p := by linarith only [hp]
  have hpl : log p < 1100 := by
    apply lt_of_mul_lt_mul_left _ hw.le
    linarith only [he,ht,hw,mul_le_mul_of_nonneg_left logThreeUpper78.le
      (Nat.cast_nonneg (α:=ℝ) t)]
  have hd0 : 0<(d:ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,_,h5,_⟩ := h
    exact_mod_cast (show 0<d by omega)
  have hdp : (d:ℝ)*log p ≤ 2^60 := by
    apply (mul_le_mul (show (d:ℝ)≤690000000000000 by exact_mod_cast hd.le)
      hpl.le hp0.le (by norm_num)).trans
    norm_num
  have hL : max 29 (log ((d:ℝ)*log p)) ≤ 42 := by
    apply max_le (by norm_num)
    have H := log_le_log (by positivity) hdp
    rw [Real.log_pow] at H
    push_cast at H
    linarith only [H,Real.log_two_lt_d9]
  apply (variableAll79 h hca hp).trans_le
  rw [show (44100:ℝ)=25*42^2 by norm_num]
  gcongr

theorem split80 {p q a b c d t u r : ℕ} {w : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hw : 0<w) (he : w*log p=(t:ℝ)*log 3)
    (hd : d<690000000000000) (hw' : w<1642) (ht : (t:ℝ)<1000*w) :
    (d:ℝ)<73000000000*u := by
  have hu := Nat.cast_nonneg (α:=ℝ) u
  linarith only [shortHeight80 h hpmin hca hw he hd ht,hu,
    mul_le_mul_of_nonneg_right ht.le hu,mul_le_mul_of_nonneg_right hw'.le hu]

theorem tiny80 {p q a b c d t u r : ℕ} {w : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hw : 0<w) (he : w*log p=(t:ℝ)*log 3)
    (hd : d<690000000000000) (hw' : w<1642) (ht : (t:ℝ)<100*w) :
    (d:ℝ)<7300000000*u := by
  have hu := Nat.cast_nonneg (α:=ℝ) u
  have ht' : (t:ℝ)<1000*w := by linarith only [hw,ht]
  linarith only [shortHeight80 h hpmin hca hw he hd ht',hu,
    mul_le_mul_of_nonneg_right ht.le hu,mul_le_mul_of_nonneg_right hw'.le hu]

end Stage80
#print axioms Stage80.split80
#print axioms Stage80.tiny80
