import Extract89
import InvClose89

namespace Stage89
open Real Cubic850 Stage77 Stage78 Stage79 Stage80
set_option maxHeartbeats 2400000

theorem large89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) : log d < 54 := by
  by_contra! h
  have hd : 0 < d := by have := H.2.2.2.2.2.2.2.2.1; omega
  have hl : 46 ≤ log d := by linarith
  have hu := (limits89 H hpmin hca hl).1
  exact noNarrow89 (extract89 H hpmin hca hl (cost89 hd hu h))

theorem fixed89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    {U n : ℕ} (hu : u ≤ U) (hn : 46 ≤ n)
    (htest : (2100000000:ℝ)*U*((n:ℝ)+1)^6 < 2.71828^n) : log d < n := by
  by_contra! h
  have hd : 0 < d := by have := H.2.2.2.2.2.2.2.2.1; omega
  have hl : 46 ≤ log d := le_trans (by exact_mod_cast hn) h
  exact noNarrow89 (extract89 H hpmin hca hl (fixedCost89 hd hu hn h htest))

theorem cap89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    {w L : ℝ} (he : w*log p=(t:ℝ)*log 3) (hl : 46 ≤ L) (hd : log d < L) :
    w < (L+4)^2 := by
  rcases width89 H hpmin hca he with h|h
  · exact h.trans_le (by nlinarith only [hl])
  · have hd0 : 1 ≤ (d:ℝ) := by
      have := H.2.2.2.2.2.2.2.2.1
      exact_mod_cast (show 1 ≤ d by omega)
    have hlog := log_nonneg hd0
    exact h.trans_le (pow_le_pow_left₀ (by linarith) (by linarith) _)

theorem largeBox89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    log d < 54 ∧ (t:ℝ)*log 3 < 3364*log p ∧ b*u < 18435 ∧
    (12 ≤ b → b*u < 15643) ∧ (500 ≤ b → b*u < 13504) := by
  have hd := large89 H hpmin hca
  obtain ⟨w,_,_,he,_⟩ := window77 H hpmin hca
  have hw : w < 3364 := by linarith only [cap89 H hpmin hca he (by norm_num) hd]
  have hp := primeLog79 hpmin
  have hp0 : 0 < log p := by linarith
  have htw : (t:ℝ)*log 3 < 3364*log p := he ▸ mul_lt_mul_of_pos_right hw hp0
  refine ⟨hd,htw,?_,?_,?_⟩
  · have h' : (b:ℝ)*u < 18435 := by
      apply lt_of_mul_lt_mul_right _ hp0.le
      linarith only [htw,hp0,product79 H hpmin hca]
    exact_mod_cast h'
  · intro hb
    have h' : (b:ℝ)*u < 15643 := by
      apply lt_of_mul_lt_mul_right _ hp0.le
      linarith only [htw,hp0,productTwelve79 H hpmin hca hb]
    exact_mod_cast h'
  · intro hb
    have h' : (b:ℝ)*u < 13504 := by
      apply lt_of_mul_lt_mul_right _ hp0.le
      linarith only [htw,hp0,productBroad79 H hpmin hca hb]
    exact_mod_cast h'

end Stage89
#print axioms Stage89.largeBox89
