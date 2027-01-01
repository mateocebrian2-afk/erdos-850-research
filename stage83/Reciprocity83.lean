import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace Stage83
open scoped NumberTheorySymbols

private theorem twoCoprime83 {B : ℕ} (hB : Odd B) : Int.gcd 2 (↑B) = 1 := by
  change Int.gcd (↑(2:ℕ)) (↑B) = 1
  rw [Int.gcd_natCast_natCast]
  exact (Nat.coprime_two_left.mpr hB).gcd_eq_one

private theorem jacobiCongr83 {x y B : ℕ} (h : x ≡ y [MOD B]) :
    J(x | B) = J(y | B) := by
  apply jacobiSym.mod_left'
  rw [← Int.natCast_emod, ← Int.natCast_emod]
  exact congrArg Nat.cast (show x%B=y%B from h)

/-- The two congruences force opposite powers of the Jacobi symbols
    at 2. In particular A need not be prime. -/
theorem reciprocityPower83 {p A m n : ℕ} (hp : p.Prime)
    (hp4 : p%4=3) (ha4 : A%4=3) (hm : Odd m)
    (h1 : p^m ≡ 2^n [MOD A]) (h2 : A ≡ 2^n [MOD p]) :
    J(2 | p)^n ≠ J(2 | A)^n := by
  have hp2 := hp.odd_of_ne_two (by omega)
  have hnz := pow_ne_zero n (jacobiSym.ne_zero (twoCoprime83 hp2))
  have hs : J(p | A)^m = J(p | A) := by
    rcases jacobiSym.trichotomy p A with h | h | h
    · rw [h,zero_pow (show m≠0 by have := Nat.odd_iff.mp hm; omega)]
    · rw [h,one_pow]
    · rw [h,hm.neg_one_pow]
  have hpa := jacobiCongr83 h1
  have hap := jacobiCongr83 h2
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.pow_left,
      jacobiSym.pow_left,hs] at hpa
  rw [Nat.cast_pow,Nat.cast_ofNat,jacobiSym.pow_left] at hap
  have hqr := jacobiSym.quadratic_reciprocity_three_mod_four hp4 ha4
  rw [hpa,hap] at hqr
  intro heq
  omega

/-- Two mutually represented squares cannot occur when both
    moduli are 3 modulo 4 and the first exponent is odd. -/
theorem reciprocity83 {p A m n : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (ha4 : A%4=3) (hm : Odd m) (hn : Even n)
    (h1 : p^m ≡ 2^n [MOD A]) (h2 : A ≡ 2^n [MOD p]) : False := by
  apply reciprocityPower83 hp hp4 ha4 hm h1 h2
  obtain ⟨k,hk⟩ := hn
  rw [hk,←two_mul,pow_mul,pow_mul,
      jacobiSym.sq_one (twoCoprime83 (hp.odd_of_ne_two (by omega))),
      jacobiSym.sq_one (twoCoprime83 (Nat.odd_iff.mpr (by omega : A%2=1)))]

/-- Equality of the two symbols at 2 suffices for arbitrary n. -/
theorem reciprocitySame83 {p A m n : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (ha4 : A%4=3) (hm : Odd m) (h2eq : J(2 | p) = J(2 | A))
    (h1 : p^m ≡ 2^n [MOD A]) (h2 : A ≡ 2^n [MOD p]) : False :=
  reciprocityPower83 hp hp4 ha4 hm h1 h2 (congrArg (fun z : ℤ => z^n) h2eq)

/-- It suffices that the two moduli coincide modulo 8. -/
theorem reciprocityEight83 {p A m n : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (h8 : p ≡ A [MOD 8]) (hm : Odd m)
    (h1 : p^m ≡ 2^n [MOD A]) (h2 : A ≡ 2^n [MOD p]) : False := by
  have ha4 : A%4=3 := (show p%4=A%4 from Nat.ModEq.of_dvd (by decide : 4∣8) h8).symm.trans hp4
  apply reciprocitySame83 hp hp4 ha4 hm _ h1 h2
  rw [jacobiSym.at_two (hp.odd_of_ne_two (by omega)),
      jacobiSym.at_two (Nat.odd_iff.mpr (by omega : A%2=1)),
      (ZMod.natCast_eq_natCast_iff p A 8).mpr h8]

end Stage83

#print axioms Stage83.reciprocityPower83
#print axioms Stage83.reciprocity83
#print axioms Stage83.reciprocitySame83
#print axioms Stage83.reciprocityEight83
