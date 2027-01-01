import Frobenius83

namespace Stage83
set_option maxHeartbeats 600000
variable {p h v : ℕ}

/-- Remove the factor associated with any proper divisor of the odd
    half-period. The full order ensures this factor is coprime to p. -/
theorem factorGap83 (hodd : Odd h)
    (hp : p.Prime) (ho : orderOf (3:ZMod p)=2*h) (hdiv : p^6 ∣ 3^h+1)
    (hv : v ∣ h) (hvlt : v<h) : p^6 < 3^(h-v) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hv0 := Nat.pos_of_dvd_of_pos hv (show 0<h by omega)
  have hvdiv : 3^v+1 ∣ 3^h+1 := by
    obtain ⟨m,hm⟩ := hv
    rw [hm] at hodd ⊢
    rw [pow_mul]
    simpa only [one_pow] using (Nat.odd_mul.mp hodd).2.nat_add_dvd_pow_add_pow (3^v) 1
  have hcop : ¬ p ∣ 3^v+1 := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff (3^v+1) p).mpr hd
    push_cast at hz
    have hs : (3:ZMod p)^(2*v)=1 := by
      rw [mul_comm,pow_mul,eq_neg_of_add_eq_zero_left hz]
      ring
    have hf := orderOf_dvd_of_pow_eq_one hs
    rw [ho] at hf
    have := Nat.le_of_dvd (show 0<2*v by omega) hf
    omega
  have hbd := Nat.le_of_dvd (show 0 < 3^h+1 by positivity)
    (((hp.coprime_iff_not_dvd.mpr hcop).pow_left 6).mul_dvd_of_dvd_of_dvd hdiv hvdiv)
  by_contra! hsmall
  have hlow := Nat.mul_le_mul_right (3^v+1) hsmall
  rw [mul_add,mul_one,←pow_add,Nat.sub_add_cancel hvlt.le] at hlow
  have : 1 < 3^(h-v) := Nat.one_lt_pow (by omega) (by decide)
  omega

/-- At the quotient by the least prime divisor, v² is at least h.
    Thus the removal in the upper bound saves at least √h in the exponent. -/
theorem gap83 (hh : 1<h) (hodd : Odd h)
    (hn : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ n : ℕ, h ≠ ℓ^n)
    (hp : p.Prime) (ho : orderOf (3:ZMod p)=2*h) (hdiv : p^6 ∣ 3^h+1) :
    ∃ v : ℕ, v ∣ h ∧ v<h ∧ h≤v^2 ∧ p^6 < 3^(h-v) := by
  have hn' : ¬ h.Prime := fun hP => hn hP 1 (pow_one h).symm
  let v := h / h.minFac
  have hm := (Nat.minFac_prime (by omega : h≠1)).one_lt
  have he : v*h.minFac=h := Nat.div_mul_cancel (Nat.minFac_dvd h)
  have hv : v ∣ h := ⟨h.minFac,he.symm⟩
  have hvlt : v<h := Nat.div_lt_self (by omega) hm
  have hmv : h.minFac ≤ v := Nat.minFac_le_div (by omega) hn'
  have hv2 : h ≤ v^2 := by rw [pow_two]; exact he ▸ Nat.mul_le_mul_left v hmv
  exact ⟨v,hv,hvlt,hv2,factorGap83 hodd hp ho hdiv hv hvlt⟩

end Stage83
#print axioms Stage83.factorGap83
#print axioms Stage83.gap83
