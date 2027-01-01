import Heavy96
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Character tests for a multiplicity change at a single position. -/
namespace Stage97
open Stage95 Stage96
open scoped NumberTheorySymbols
set_option maxHeartbeats 1500000

/-- At entries a < b this is (b-a)/gcd(b,b-a). -/
def modulus97 (a b : ℕ) := part95 b a 1 - part95 a b 1

/-- Only these primes of the upper entry can have nonzero change in a match. -/
def active97 (a b q : ℕ) : Prop := q.Prime ∧ q ∣ b ∧ ¬ q ∣ modulus97 a b

/-- The modulus can be obtained from the upper entry and the gap. -/
theorem modulusEq97 {a b : ℕ} (ha : 0<a) (hab : a<b) :
    modulus97 a b = (b-a) / Nat.gcd b (b-a) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  rw [modulus97,part95,part95,pow_one,pow_one,Nat.gcd_self_sub_right hab.le,Nat.gcd_comm b a]
  apply Nat.mul_left_cancel hg
  rw [Nat.mul_sub,Nat.mul_div_cancel' (Nat.gcd_dvd_right a b),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),Nat.mul_div_cancel' (Nat.dvd_sub
      (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b))]

private theorem reducedData {a b : ℕ} (ha : 0<a) (hab : a<b) :
    part95 a b 1 ≤ part95 b a 1 ∧
    (part95 a b 1 * part95 b a 1).Coprime (modulus97 a b) := by
  unfold modulus97 part95
  rw [pow_one,pow_one,Nat.gcd_comm b a]
  have hc := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha)
  have he := Nat.div_le_div_right (c:=a.gcd b) hab.le
  exact ⟨he, ((Nat.coprime_sub_self_right he).mpr hc).mul_left
    ((Nat.coprime_self_sub_right he).mpr hc.symm)⟩

private theorem valParity {a b : ℕ} (ha : 0<a) (hab : a<b) (q : ℕ) :
    (a*b).factorization q % 2 =
      (part95 a b 1 * part95 b a 1).factorization q % 2 := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have he : a*b = (a.gcd b)^2*(part95 a b 1 * part95 b a 1) := by
    unfold part95
    rw [pow_one,pow_one,Nat.gcd_comm b a,pow_two,mul_mul_mul_comm,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rw [he,Nat.factorization_mul (by positivity)
    (Nat.mul_pos (partPos95 ha _ _) (partPos95 (ha.trans hab) _ _)).ne',
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  omega

private theorem activeOfMem {a b q : ℕ} (ha : 0<a) (hab : a<b)
    (hs : ∀ p : ℕ, p.Prime → p∣a → p∣b)
    (hq : q ∈ (part95 a b 1 * part95 b a 1).primeFactors) : active97 a b q := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  refine ⟨hp,?_,fun h => hp.ne_one (Nat.eq_one_of_dvd_coprimes
    (reducedData ha hab).2 hd h)⟩
  rcases hp.dvd_mul.mp hd with d|d
  · exact hs q hp (d.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
  exact d.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))

theorem activeOfOdd97 {a b q : ℕ} (ha : 0<a) (hab : a<b)
    (hs : ∀ p : ℕ, p.Prime → p∣a → p∣b)
    (hq : q.Prime) (ho : (a*b).factorization q % 2 = 1) : active97 a b q := by
  rw [valParity ha hab] at ho
  exact activeOfMem ha hab hs (Nat.mem_primeFactors.mpr ⟨hq,
    Nat.dvd_of_factorization_pos (by omega),
    (Nat.mul_pos (partPos95 ha _ _) (partPos95 (ha.trans hab) _ _)).ne'⟩)

/-- Multiplicative test modulo the reduced gap. Only its values on the active
    primes must square to one. The codomain need not be a group. -/
def character97 (a b : ℕ) {G : Type} [CommMonoid G] (χ : ℕ →* G) : Prop :=
  (∀ u v : ℕ, u ≡ v [MOD modulus97 a b] → χ u = χ v) ∧
  (∀ q : ℕ, active97 a b q → χ q ^ 2 = 1)

private theorem imageOne {G : Type} [CommMonoid G] {χ : ℕ →* G}
    {z : ℕ} (hz : 0<z) (test : ∀ p ∈ z.primeFactors, χ p ^ 2 = 1) :
    χ z ^ 2 = 1 := by
  have he : (∏ p ∈ z.primeFactors, p ^ z.factorization p) = z :=
    Nat.factorization_prod_pow_eq_self hz.ne'
  rw [←he,map_prod,←Finset.prod_pow]
  apply Finset.prod_eq_one
  intro p hp
  rw [map_pow,←pow_mul,mul_comm,pow_mul,test p hp,one_pow]

/-- Every test gives one parity relation on the set of changing primes. -/
theorem relation97 {G : Type} [CommMonoid G] {χ : ℕ →* G}
    {a b : ℕ} (ha : 0<a) (hab : a<b)
    (hs : ∀ p : ℕ, p.Prime → p∣a → p∣b) (hc : character97 a b χ) :
    let z := part95 a b 1 * part95 b a 1
    (∏ p ∈ z.primeFactors, χ p ^ (z.factorization p % 2)) = 1 := by
  let z := part95 a b 1 * part95 b a 1
  have hz : 0<z := Nat.mul_pos (partPos95 ha _ _) (partPos95 (ha.trans hab) _ _)
  have sq : ∀ p ∈ z.primeFactors, χ p ^ 2 = 1 := fun p hp =>
    hc.2 _ (activeOfMem ha hab hs hp)
  have hχ : χ (part95 a b 1) = χ (part95 b a 1) :=
    hc.1 _ _ ((Nat.modEq_iff_dvd' (reducedData ha hab).1).mpr (dvd_refl _))
  have hzχ : χ z = 1 := by
    unfold z
    rw [map_mul,←hχ,←pow_two]
    apply imageOne (partPos95 ha _ _)
    intro p hp
    exact sq _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _,hz.ne'⟩)
  have he : (∏ p ∈ z.primeFactors, p ^ z.factorization p) = z :=
    Nat.factorization_prod_pow_eq_self hz.ne'
  change (∏ p ∈ z.primeFactors, χ p ^ (z.factorization p % 2)) = 1
  rw [←hzχ]
  conv_rhs => rw [←he,map_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [map_pow]
  have ht := Nat.mod_add_div (z.factorization p) 2
  conv_rhs => rw [←ht,pow_add,pow_mul,sq p hp,one_pow,mul_one]

/-- A detected odd change forces a *different* detected odd change at the
    same position. An arbitrary product of rows is allowed. -/
theorem propagate97 {G : Type} [CommMonoid G] {χ : ℕ →* G}
    {a b q : ℕ} (ha : 0<a) (hab : a<b)
    (hs : ∀ p : ℕ, p.Prime → p∣a → p∣b) (hc : character97 a b χ)
    (hq : q.Prime) (ho : (a*b).factorization q % 2 = 1) (ht : χ q ≠ 1) :
    ∃ r : ℕ, active97 a b r ∧ r ≠ q ∧ (a*b).factorization r % 2 = 1 ∧ χ r ≠ 1 := by
  let z := part95 a b 1 * part95 b a 1
  have hz : 0<z := Nat.mul_pos (partPos95 ha _ _) (partPos95 (ha.trans hab) _ _)
  rw [valParity ha hab] at ho
  have hq' : q ∈ z.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,
    Nat.dvd_of_factorization_pos (by change z.factorization q % 2 = 1 at ho; omega),hz.ne'⟩
  by_contra hn
  have he := relation97 ha hab hs hc
  change (∏ p ∈ z.primeFactors, χ p ^ (z.factorization p % 2)) = 1 at he
  rw [Finset.prod_eq_single_of_mem q hq'] at he
  · change z.factorization q % 2 = 1 at ho
    rw [ho,pow_one] at he
    exact ht he
  intro r hr hrq
  by_cases hv : z.factorization r % 2 = 1
  · have hχ : χ r = 1 := by
      by_contra h
      exact hn ⟨r,activeOfMem ha hab hs hr,hrq,(valParity ha hab r).trans hv,h⟩
    rw [hχ,one_pow]
  rw [show z.factorization r % 2 = 0 by omega,pow_zero]

end Stage97
