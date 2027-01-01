import Order79

namespace Stage79
open Cubic850

/-- Removing the common period leaves a positive quotient k coprime to u.
    The divisibility at the common period costs a factor k in the exponent. -/
theorem divisor79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (htp : t < p) :
    ∃ k : ℕ, 0 < k ∧ t-u = Nat.gcd (t-u) (p-1)*k ∧
      Nat.Coprime k u ∧ p^(2*b*k) < 3^(t-u) := by
  have hdiv := (exactValuations79 h hca htp).2.2
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,_,hto,hcop,_⟩ := algebraic_reduction hp hq h5 h11 ha hc h6 hb
    (by omega) hr (by omega) hu ho hx hy
  let g := Nat.gcd (t-u) (p-1)
  have hn : 0 < t-u := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  obtain ⟨k,hk⟩ : g ∣ t-u := Nat.gcd_dvd_left _ _
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,mul_zero] at hk
    omega)
  have hc' : Nat.Coprime (t-u) u := (Nat.coprime_sub_self_left (by omega)).mpr hcop
  have hku : Nat.Coprime k u := hc'.of_dvd_left (by rw [hk]; exact dvd_mul_left _ _)
  have he : 2 ∣ g := by
    have huodd := Nat.odd_iff.mp ho
    have htodd := Nat.odd_iff.mp hto
    have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact Nat.dvd_gcd (by omega) (by omega)
  have half := prime_half (b := b) hp h5 (show 3 ≤ g+1 by omega)
    (Nat.odd_iff.mpr (by omega)) (by simpa [g] using hdiv)
  rw [Nat.add_sub_cancel] at half
  have sq := Nat.pow_lt_pow_left half (by decide : 2 ≠ 0)
  rw [←pow_mul,←pow_mul,Nat.div_mul_cancel he,Nat.mul_comm b 2] at sq
  have lt := Nat.pow_lt_pow_left sq hk0.ne'
  rw [←pow_mul,←pow_mul,←hk] at lt
  exact ⟨k,hk0,hk,hku,lt⟩

end Stage79

#print axioms Stage79.divisor79
