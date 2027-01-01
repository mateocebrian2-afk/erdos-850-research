import Period82

namespace Stage82
open Cubic850 Stage79 Real
set_option maxHeartbeats 2300000

/-- At the least signed period the multiplier is k*j. Its coprimality
    and archimedean lower bound hold without a logarithmic forms premise. -/
theorem signed82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    ∃ k j : ℕ, 0<k ∧ 0<j ∧ t-3=Nat.gcd (t-3) (p-1)*k ∧
      Nat.gcd (t-3) (p-1)=2*halfOrder82 p*j ∧ Nat.Coprime (k*j) 3 ∧
      12*((k*j:ℕ):ℝ)*Real.log p < t*Real.log 3 ∧
      p^6 ∣ 9^(halfOrder82 p)-1 ∧ p^6<3^(halfOrder82 p) := by
  obtain ⟨k,hk,hg,_,_⟩ := quotient79 h hpmin hca
  obtain ⟨_,⟨j,hj⟩,hdiv,hhalf⟩ := familyPeriod82 h hpmin hca
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,_,hto,hcop,_⟩ := algebraic_reduction hp hq h5 h11 ha hc h6 hb
    (by omega) hr (by omega) hu ho hx hy
  have he : 2 ∣ Nat.gcd (t-3) (p-1) := by
    have htodd := Nat.odd_iff.mp hto
    have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact Nat.dvd_gcd (by omega) (by omega)
  have heq : Nat.gcd (t-3) (p-1)=2*halfOrder82 p*j := by
    rw [mul_assoc, ←hj, Nat.mul_div_cancel' he]
  have htotal : t-3 = 2*halfOrder82 p*(k*j) := by
    rw [hg, heq]
    ring
  have hj0 : 0<j := by
    by_contra! hsmall
    rw [show j=0 by omega,mul_zero,mul_zero] at htotal
    omega
  have hcp : Nat.Coprime (k*j) 3 := by
    have hc' : Nat.Coprime (t-3) 3 := (Nat.coprime_sub_self_left (by omega)).mpr hcop
    exact hc'.of_dvd_left (by rw [htotal]; exact dvd_mul_left _ _)
  refine ⟨k,j,hk,hj0,hg,heq,hcp,?_,hdiv,hhalf⟩
  have hp0 := hp.pos
  have L := Real.log_lt_log (show (0:ℝ)<(p:ℝ)^6 by positivity)
    (show (p:ℝ)^6<(3:ℝ)^(halfOrder82 p) by exact_mod_cast hhalf)
  rw [Real.log_pow,Real.log_pow] at L
  push_cast at L
  have L' := mul_lt_mul_of_pos_left L (show 0<(2:ℝ)*(↑(k*j:ℕ)) by positivity)
  have ht' : 2*(halfOrder82 p:ℝ)*(↑(k*j:ℕ)) ≤ t := by
    exact_mod_cast (show 2*halfOrder82 p*(k*j) ≤ t by rw [←htotal]; omega)
  linarith only [L',mul_le_mul_of_nonneg_right ht' (Real.log_pos (by norm_num : (1:ℝ)<3)).le]

end Stage82

#print axioms Stage82.signed82
