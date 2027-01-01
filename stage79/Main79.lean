import Product79
import Budget79
import Divisor79

namespace Stage79
open Cubic850 Real
set_option maxHeartbeats 1500000

/-- The uniform upper bound for t and the binary exponent has no
    external linear forms hypothesis. -/
theorem shift79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    (t:ℝ)*log 3 < (22.8+4.23*log (log p))^2*log p ∧
    (670*t)^2 < p ∧ (167*2^c)^2 < p :=
  budget79 h hpmin hca (primeLog79 hpmin) (uSmall79 h hpmin hca)
    (variableAll79 h hca (primeLog79 hpmin)) (gap79 h hpmin hca)

theorem power79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) : d^100<p^83 := by
  have H := gap79 h hpmin hca
  obtain ⟨hp,_,_,_,_,_,_,_,hd,_⟩ := h
  have hd0 : 0<d := by omega
  have hp0 := hp.pos
  have hh : (d:ℝ)^100 < (p:ℝ)^83 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    push_cast
    linarith only [H]
  exact_mod_cast hh

/-- In particular b is determined by p. -/
theorem valuations79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    padicValNat p (3^(p-1)-1) = b ∧ padicValNat p (3^(t-u)-1) = b ∧
    p^b ∣ 3^(Nat.gcd (t-u) (p-1))-1 := by
  have ht := (shift79 h hpmin hca).2.1
  exact exactValuations79 h hca ((show t≤(670*t)^2 by nlinarith).trans_lt ht)

theorem quotient79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    ∃ k : ℕ, 0<k ∧ t-u=Nat.gcd (t-u) (p-1)*k ∧ Nat.Coprime k u ∧
      2*(b:ℝ)*k*log p < (t:ℝ)*log 3 := by
  have ht := (shift79 h hpmin hca).2.1
  obtain ⟨k,hk,hg,hc,he⟩ :=
    divisor79 h hca ((show t≤(670*t)^2 by nlinarith).trans_lt ht)
  refine ⟨k,hk,hg,hc,?_⟩
  have hp0 : 0<p := by omega
  have H := log_lt_log (show (0:ℝ)<(p:ℝ)^(2*b*k) by positivity)
    (show (p:ℝ)^(2*b*k)<3^t by exact_mod_cast (he.trans_le (Nat.pow_le_pow_right (by decide : 0<3) (Nat.sub_le t u))))
  rw [Real.log_pow,Real.log_pow] at H
  push_cast at H
  exact H

end Stage79

#print axioms Stage79.shift79
#print axioms Stage79.power79
#print axioms Stage79.valuations79
#print axioms Stage79.quotient79
