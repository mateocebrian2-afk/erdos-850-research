import Caps82

namespace Stage82
open Cubic850 Stage77 Stage79 Stage80 Real
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 5500

/-- A direct integer version of the global cubic ceiling. -/
theorem powerCeiling82 {p q a b c d t r : ℕ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hm : scope80 p) : 3^t < p^720 := by
  obtain ⟨w,_,_,he,_⟩ := window77 h hpmin hca
  have hw := (caps82 h hpmin hca he hm).1
  have hpl : 0<log p := by linarith only [primeLog79 hpmin]
  have hp0 : 0<p := by omega
  have H : (3:ℝ)^t < (p:ℝ)^720 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,←he]
    push_cast
    exact mul_lt_mul_of_pos_right hw hpl
  exact_mod_cast H

/-- A lower bound on the ternary exponent also bounds the prime. -/
theorem largeFrom82 {p q a b c d t r N : ℕ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hm : scope80 p) (ht : 720*N ≤ t) : 3^N < p := by
  have H := (Nat.pow_le_pow_right (by decide : 0<3) ht).trans_lt
    (powerCeiling82 h hpmin hca hm)
  rw [Nat.mul_comm 720 N,pow_mul] at H
  exact lt_of_not_ge (fun hp => (not_le_of_gt H) (Nat.pow_le_pow_left hp _))

/-- The cutoff follows by contradiction, without a logarithmic forms premise. -/
theorem large82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (ht : 3600000 ≤ t) : 3^5000 < p := by
  by_contra! hp
  exact (not_lt_of_ge hp) (largeFrom82 h hpmin hca (Or.inl hp) ht)

end Stage82

#print axioms Stage82.powerCeiling82
#print axioms Stage82.largeFrom82
#print axioms Stage82.large82
