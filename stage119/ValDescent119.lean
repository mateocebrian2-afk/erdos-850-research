import StepDescent119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

theorem valDescent119 {p h : ℕ} {S : primes118} {a : values118}
    {i : Fin 3} {e : exps118}
    (hs : disjoint118 S) (ha : 0<a i) (hp : p∈S i)
    (hd : p^h ∣ 2*term118 S a e i) :
    h ≤ (2*a i).factorization p + e i p := by
  have hp' := (hs.1 i).2 p hp
  have hc : (p^h).Coprime (∏ q ∈ (S i).erase p, q^(e i q)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hq
    exact (((Nat.coprime_primes hp' ((hs.1 i).2 q hq')).mpr (Ne.symm hne)).pow_left h).pow_right _
  unfold term118 at hd
  rw [← Finset.mul_prod_erase _ _ hp,←mul_assoc,←mul_assoc] at hd
  have hh := hc.dvd_of_dvd_mul_right hd
  have hp0 := hp'.pos
  have ht := (hp'.pow_dvd_iff_le_factorization (by positivity)).mp hh
  rwa [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_pow_self hp'] at ht

/-- Only the two other rows must follow their prescribed progressions.
The equation alone then forces the remaining signed exponent to grow. -/
theorem forceDescent119 {u h p : ℕ} {S : primes118} {a : values118}
    {E : ℕ → exps118} {e : signedExps118} {i : Fin 3}
    (hs : disjoint118 S) (ha : 0<a i) (hp : p∈S i)
    (hl : allShifts118 u S a E) (he : exactDescent119 u S a e)
    (hr : ∀ j, j≠i → ∀ q ∈ S j,
      e j q ≡ (E (p^h).totient j q:ℤ) [ZMOD ((p^h).totient:ℤ)]) :
    h ≤ (2*a i).factorization p + (e i p).toNat := by
  have hp' := (hs.1 i).2 p hp
  have hm := pow_pos hp'.pos h
  have hL := Nat.totient_pos.mpr hm
  obtain ⟨y,hy⟩ := hl _ hL h _ hm
  apply valDescent119 (e:=posDescent119 e) hs ha hp
  apply stepDescent119 hs he _ _ hy
  · have hh : h≤shift118 (E (p^h).totient) y (p^h).totient h i p :=
      (Nat.le_add_right h (y i p)).trans
        ((Nat.le_mul_of_pos_left _ hL).trans (Nat.le_add_left _ _))
    exact (pow_dvd_pow p hh).trans (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun q => q^(shift118 (E (p^h).totient) y (p^h).totient h i q)) hp) _)
  · intro j hj q hq
    have hne : q≠p := by
      rintro rfl
      exact hj (hs.2 j i _ hq hp)
    exact ((Nat.coprime_primes ((hs.1 j).2 q hq) hp').mpr hne).pow_right _
  · intro j hj q hq
    apply (hr j hj q hq).trans
    rw [Int.natCast_modEq_iff]
    unfold shift118
    simpa only [add_zero] using ((dvd_mul_right (p^h).totient (h+y j q)).modEq_zero_nat.symm.add_left
      (E (p^h).totient j q))

end Stage119
