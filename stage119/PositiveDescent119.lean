import ValDescent119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

def followsDescent119 (S : primes118) (E : ℕ → exps118) (L : ℕ) (e : signedExps118) :=
  ∀ i, ∀ q ∈ S i, e i q ≡ (E L i q:ℤ) [ZMOD (L:ℤ)]

def largeDescent119 (S : primes118) (a : values118) (h B : ℕ) :=
  ∀ i, ∀ p ∈ S i, B+(2*a i).factorization p ≤ h

theorem positiveDescent119 {u h B L : ℕ} {S : primes118} {a : values118}
    {E : ℕ → exps118} {e : signedExps118}
    (hs : disjoint118 S) (ha : ∀ i, 0<a i) (hB : 0<B)
    (hh : largeDescent119 S a h B) (hL : 0<L)
    (hd : ∀ i, ∀ p ∈ S i, (p^h).totient∣L)
    (hc : ∀ i p, compatibleProfile118 (fun m => E m i p))
    (hl : allShifts118 u S a E) (he : exactDescent119 u S a e)
    (hr : followsDescent119 S E L e) :
    ∀ i, ∀ p ∈ S i, (B:ℤ) ≤ e i p := by
  intro i p hp
  have hp0 := Nat.totient_pos.mpr (pow_pos ((hs.1 i).2 p hp).pos h)
  have hw : h ≤ (2*a i).factorization p + (e i p).toNat := by
    apply forceDescent119 hs (ha i) hp hl he
    intro j _ q hq
    apply ((hr j q hq).of_dvd (show ((p^h).totient:ℤ)∣(L:ℤ) by exact_mod_cast hd i p hp)).trans
    rw [Int.natCast_modEq_iff]
    exact (hc j q).2 _ _ hp0 hL (hd i p hp)
  have hh' := hh i p hp
  omega

theorem termDescent119 {S : primes118} {a : values118} {e : signedExps118}
    (he : ∀ i, ∀ p ∈ S i, 0 ≤ e i p) (i : Fin 3) :
    signedTerm118 S a e i = (term118 S a (posDescent119 e) i : ℚ) := by
  unfold signedTerm118 term118 posDescent119
  push_cast
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [← zpow_natCast,Int.toNat_of_nonneg (he i p hp)]

end Stage119
