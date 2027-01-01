import Pair81

namespace Stage81

/-- Write s*i = 1+u*j with nonnegative exponents. The monomial
    x^i*z^j simultaneously supplies both powers needed for interpolation,
    even if the two moduli are unrelated. -/
theorem bezout81 (u s : ℕ) (x z M N : ℤ)
    (hu : 1<u) (hs : 0<s) (hc : Nat.Coprime s u)
    (hx : M ∣ x-1) (hz : M ∣ z-1) (he : x^u*z^s ≡ 1 [ZMOD N]) :
    ∃ R : ℤ, M ∣ R-1 ∧ R^s ≡ x [ZMOD N] ∧ R^u*z ≡ 1 [ZMOD N] := by
  obtain ⟨i,hi⟩ := Nat.exists_mul_emod_eq_one_of_coprime hc hu
  have hi0 : 0 < i := Nat.pos_of_ne_zero (fun h => by simp [h] at hi)
  have heq : 1 ≡ s*i [MOD u] := (Nat.mod_eq_of_lt hu).trans hi.symm
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (Nat.mul_pos hs hi0)).mp heq
  have hij : i*s = 1+u*j := by
    rw [Nat.mul_comm i s,←hj,Nat.add_sub_of_le (Nat.mul_pos hs hi0)]
  refine ⟨x^i*z^j,?_,?_,?_⟩
  · have h1 : (1:ℤ) ≡ x [ZMOD M] := Int.modEq_iff_dvd.mpr hx
    have h2 : (1:ℤ) ≡ z [ZMOD M] := Int.modEq_iff_dvd.mpr hz
    apply Int.modEq_iff_dvd.mp
    simpa only [one_pow,one_mul] using (h1.pow i).mul (h2.pow j)
  · have hr : (x^i*z^j)^s = x*(x^u*z^s)^j := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,hij,
        Nat.mul_comm j s,pow_add,pow_one,mul_assoc]
    rw [hr]
    simpa only [one_pow,mul_one] using (he.pow j).mul_left x
  · have hr : (x^i*z^j)^u*z = (x^u*z^s)^i := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
        Nat.mul_comm s i,hij,Nat.mul_comm i u,Nat.mul_comm j u,pow_add,pow_one]
      ring
    rw [hr]
    simpa only [one_pow] using he.pow i

end Stage81

#print axioms Stage81.bezout81
