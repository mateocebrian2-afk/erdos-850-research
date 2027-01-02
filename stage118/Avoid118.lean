import Irrational118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem avoid118 {p : ℕ} {e : ℕ → ℕ} (hp : p.Prime)
    (hc : compatibleProfile118 e) (hi : irrational118 p e)
    {A : Set ℤ} (ha : A.Finite) :
    ∃ h : ℕ, ∀ L : ℕ, 0<L → p^h∣L → ∀ t ∈ A, ¬ (e L : ℤ) ≡ t [ZMOD (L : ℤ)] := by
  have H (t : ℤ) : ∃ n : ℕ, ¬ (e (p^n) : ℤ) ≡ t [ZMOD ((p^n : ℕ) : ℤ)] := by
    obtain ⟨n,hn⟩ := hi 1 t.toNat (-t).toNat (by decide)
    refine ⟨n,fun h => hn ?_⟩
    rw [one_mul,←Int.natCast_modEq_iff,Nat.cast_add]
    have he := h.add_right (↑(-t).toNat)
    rwa [show t + (↑(-t).toNat : ℤ) = ↑t.toNat by omega] at he
  choose n hn using H
  obtain ⟨h,hh⟩ := (ha.image n).bddAbove
  refine ⟨h,fun L hL hd t ht he => hn t ?_⟩
  have hle : n t ≤ h := hh (Set.mem_image_of_mem n ht)
  have hd' := (pow_dvd_pow p hle).trans hd
  exact (Int.natCast_modEq_iff.mpr (hc.2 _ _ (pow_pos hp.pos _) hL hd')).symm.trans
    (he.of_dvd (Int.natCast_dvd_natCast.mpr hd'))

end Stage118
