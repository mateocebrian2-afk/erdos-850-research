import BaseOrder115

/-! LTE with mixed odd and dyadic coordinates. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 1300000

private theorem dyadicOrder115 {A B : ℕ} (h4 : 4∣A-B) (hBA : B<A)
    (hu : ¬2∣A) (f : ℕ) :
    emultiplicity 2 (A^f-B^f) = emultiplicity 2 (A-B) + emultiplicity 2 f := by
  iterate 3 rw [← Int.natCast_emultiplicity]
  rw [Int.ofNat_sub (Nat.pow_le_pow_left hBA.le f)]
  rw [← Int.natCast_dvd_natCast] at h4 hu
  rw [Int.natCast_sub hBA.le] at *
  push_cast at *
  exact Int.two_pow_sub_pow' f h4 hu

theorem evenOrder115 {A B m : ℕ} (h4 : 4∣A-B) (hBA : B<A) (hco : A.Coprime m)
    (h : ∀ p : ℕ, p.Prime → p∣m → A ≡ B [MOD p]) (f : ℕ) :
    A^f ≡ B^f [MOD m] ↔ m∣f*(A-B) := by
  have he : ∀ p k : ℕ, p.Prime → p^k∣m →
      (p^k∣A^f-B^f ↔ p^k∣f*(A-B)) := by
    intro p k hp hpk
    by_cases hk : k=0
    · simp [hk]
    have hpm := (dvd_pow_self p hk).trans hpk
    have hu : ¬p∣A := fun hd => hp.not_dvd_one
      (hco.gcd_eq_one ▸ Nat.dvd_gcd hd hpm)
    have ha := (Nat.modEq_iff_dvd' hBA.le).mp (h p hp hpm).symm
    rw [pow_dvd_iff_le_emultiplicity,pow_dvd_iff_le_emultiplicity]
    rw [emultiplicity_mul hp.prime,add_comm]
    by_cases h2 : p=2
    · subst p
      rw [dyadicOrder115 h4 hBA hu]
    rw [Nat.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two h2) ha hu f]
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hBA.le f),
    Nat.dvd_iff_prime_pow_dvd_dvd,Nat.dvd_iff_prime_pow_dvd_dvd (f*(A-B)) m]
  exact ⟨fun h p k hp hk => (he p k hp hk).mp (h p k hp hk),
    fun h p k hp hk => (he p k hp hk).mpr (h p k hp hk)⟩

end Stage115
