import Moves97

/-! Removing impossible changes by simultaneous congruences. -/
namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1500000

private theorem isolate {z q l e : ℕ} (hz : 0<z)
    (h : ∀ r : ℕ, r.Prime → r ≠ q → r∣z → r^(z.factorization r * e) ≡ 1 [MOD l]) :
    z^e ≡ q^(z.factorization q * e) [MOD l] := by
  have he : (∏ r ∈ z.primeFactors, r ^ z.factorization r) = z :=
    Nat.factorization_prod_pow_eq_self hz.ne'
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  conv_lhs => rw [←he,←Finset.prod_pow,Nat.cast_prod]
  rw [Finset.prod_eq_single q]
  · rw [pow_mul]
  · intro r hr hrq
    rw [←pow_mul]
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ l).mpr
      (h r (Nat.prime_of_mem_primeFactors hr) hrq (Nat.dvd_of_mem_primeFactors hr))
  · intro hq
    have hzero : z.factorization q=0 := by
      by_contra hn
      exact hq (show q ∈ z.factorization.support from Finsupp.mem_support_iff.mpr hn)
    simp [hzero]

theorem companion97 {a b F q l e : ℕ} (ha : 0<a) (hab : a<b)
    (hf : F∣b-a) (hl : l∣step97 F b)
    (ht : ¬ q^(jump97 a b q * e) ≡ 1 [MOD l]) :
    ∃ r : ℕ, r.Prime ∧ r≠q ∧ 0<jump97 a b r ∧ ¬ r^(jump97 a b r * e) ≡ 1 [MOD l] := by
  by_contra! hn
  have hb := ha.trans hab
  have side {u v : ℕ} (hu : 0<u) (hv : 0<v) (h : ∀ r, jump97 a b r = jump97 u v r) :
      part95 u v 1 ^ e ≡ q^((u.factorization q - v.factorization q)*e) [MOD l] := by
    rw [←reducedJump97 hu hv]
    apply isolate (partPos95 hu _ _)
    intro r hp hrq hr
    have hpos := hp.factorization_pos_of_dvd (partPos95 hu v 1).ne' hr
    rw [reducedJump97 hu hv] at hpos ⊢
    have he : jump97 a b r = u.factorization r - v.factorization r := by
      rw [h]; unfold jump97; omega
    rw [←he]
    exact hn r hp hrq (by omega)
  have he := (side ha hb (fun _ => rfl)).symm.trans
    (((jumpGap97 ha hab hf).of_dvd hl).pow e)
  have h := he.trans (side hb ha (fun _ => Nat.add_comm _ _))
  apply ht
  unfold jump97
  rcases le_total (a.factorization q) (b.factorization q) with hle|hle
  · rw [Nat.sub_eq_zero_of_le hle,add_zero]
    simpa only [Nat.sub_eq_zero_of_le hle,zero_mul,pow_zero] using h.symm
  · rw [Nat.sub_eq_zero_of_le hle,zero_add]
    simpa only [Nat.sub_eq_zero_of_le hle,zero_mul,pow_zero] using h

end Stage97
