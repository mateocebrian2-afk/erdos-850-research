import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace Stage84
open scoped NumberTheorySymbols
set_option maxHeartbeats 1500000

private theorem oddJacobi84 (x : ℤ) (M : ℕ) {j : ℕ} (hj : Odd j) :
    J(x^j | M) = J(x | M) := by
  rw [jacobiSym.pow_left]
  rcases jacobiSym.trichotomy x M with h|h|h
  · rw [h,zero_pow (show j≠0 by have := Nat.odd_iff.mp hj; omega)]
  · rw [h,one_pow]
  · rw [h,hj.neg_one_pow]

/-- At c=4 the normalized factor A receives the negative of a power
    of two modulo p. Its residue modulo 8 also sees the other factor,
    which is always 5 modulo 8. Both possible odd exponents n lead to
    a contradiction when p is 3 modulo 4. -/
theorem fourJacobi84 {p A m n : ℕ} (hp4 : p%4=3) (hm : Odd m) (hn : Odd n)
    (h8 : A*5+2^n ≡ p [MOD 8]) (h1 : p^m ≡ 2^n [MOD A])
    (h2 : (A:ZMod p) = -(2:ZMod p)^n) : False := by
  have hpa : J((p:ℤ)^m | A) = J((2:ℤ)^n | A) := by
    apply jacobiSym.mod_left'
    rw [← Nat.cast_pow, show (2:ℤ) = ↑(2:ℕ) by rfl, ← Nat.cast_pow,
        ← Int.natCast_emod, ← Int.natCast_emod]
    exact congrArg Nat.cast (show p^m % A = 2^n % A from h1)
  have hap : J(A | p) = J((-2:ℤ)^n | p) := by
    apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    rw [hn.neg_pow]
    push_cast
    exact h2
  rw [oddJacobi84 _ _ hm,oddJacobi84 _ _ hn] at hpa
  rw [oddJacobi84 _ _ hn] at hap
  have hn8 : 2^n%8=2 ∨ 2^n%8=0 := by
    by_cases h : n=1
    · left; rw [h]; decide
    · right
      have := Nat.odd_iff.mp hn
      exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 3≤n by omega))
  unfold Nat.ModEq at h8
  have hA2 : A%2=1 := by omega
  have hp2 : p%2=1 := by omega
  have hqr := jacobiSym.quadratic_reciprocity_if hp2 hA2
  rw [hpa,hap,jacobiSym.at_two (Nat.odd_iff.mpr hA2),
    jacobiSym.at_neg_two (Nat.odd_iff.mpr hp2),ZMod.χ₈_nat_eq_if_mod_eight,
    ZMod.χ₈'_nat_eq_if_mod_eight] at hqr
  split_ifs at hqr <;> omega

end Stage84
#print axioms Stage84.fourJacobi84
