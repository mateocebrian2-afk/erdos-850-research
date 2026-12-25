import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Erdős Problem 850: basic facts about the primes whose exponents change

A *match* is a pair of positive integers `x < y` such that `x + i` and `y + i` have the same
prime factors for `i = 0, 1, 2`. For a match, `E x y i` is the set of primes whose exponent in
`y + i` differs from its exponent in `x + i`, and `S x y` is the union over the three offsets.

This file proves, with no computation:
* every changing prime divides `y - x`;
* an odd prime changes at one offset only;
* each offset has a prime whose exponent increases;
* `2` cannot increase at both endpoints;
* hence `3 ≤ (S x y).card`;
* the progression identity `2 R₀ R₂ - R₀ R₁ - R₁ R₂ - R₀ - R₂ + 2 R₁ = 0` for `Rᵢ = (y+i)/(x+i)`;
* the test at a changing odd prime: if `p ∈ E x y i` is odd and `j ≠ i`, then `p ∤ x + j` and
  `y + j ≡ x + j [MOD p]`, that is, the ratio at offset `j` is `1` modulo `p`.
-/

namespace Erdos850

/-- The statement of Erdős Problem 850: positive `x < y` with equal prime supports at offsets
`0, 1, 2`. -/
def IsMatch (x y : ℕ) : Prop :=
  0 < x ∧ x < y ∧ ∀ i, i < 3 → (x + i).primeFactors = (y + i).primeFactors

/-- The primes whose exponent changes at offset `i`. -/
def E (x y i : ℕ) : Finset ℕ :=
  (x + i).primeFactors.filter fun p => (x + i).factorization p ≠ (y + i).factorization p

/-- All primes whose exponent changes at some offset. -/
def S (x y : ℕ) : Finset ℕ := E x y 0 ∪ E x y 1 ∪ E x y 2

/-- Offset `i` of the pair `x, y` is square: all exponents agree in parity. -/
def SquareAt (x y i : ℕ) : Prop := ∀ p, (x + i).factorization p % 2 = (y + i).factorization p % 2

variable {x y : ℕ}

lemma mem_E {i p : ℕ} :
    p ∈ E x y i ↔ p ∈ (x + i).primeFactors ∧ (x + i).factorization p ≠ (y + i).factorization p := by
  simp [E]

lemma prime_dvd_of_mem_E {i p : ℕ} (hp : p ∈ E x y i) : p.Prime ∧ p ∣ x + i :=
  ⟨Nat.prime_of_mem_primeFactors (mem_E.1 hp).1, Nat.dvd_of_mem_primeFactors (mem_E.1 hp).1⟩

/-- Every prime dividing `x + i` divides `y - x`. -/
lemma dvd_gap {i p : ℕ} (h : IsMatch x y) (hi : i < 3) (hp : p ∈ (x + i).primeFactors) :
    p ∣ y - x := by
  have hy : p ∈ (y + i).primeFactors := by rw [← h.2.2 i hi]; exact hp
  have h1 : p ∣ x + i := Nat.dvd_of_mem_primeFactors hp
  have h2 : p ∣ y + i := Nat.dvd_of_mem_primeFactors hy
  have e : y - x = (y + i) - (x + i) := by omega
  rw [e]
  exact Nat.dvd_sub h2 h1

/-- A prime dividing two of `x, x+1, x+2` is `2`, and the two offsets are `0` and `2`. -/
lemma offsets_of_dvd_two {i j p : ℕ} (hi : i < 3) (hj : j < 3) (hij : i < j) (hp : p.Prime)
    (h1 : p ∣ x + i) (h2 : p ∣ x + j) : p = 2 ∧ i = 0 ∧ j = 2 := by
  have hd : p ∣ j - i := by
    have e : j - i = (x + j) - (x + i) := by omega
    rw [e]; exact Nat.dvd_sub h2 h1
  have hpos : 0 < j - i := by omega
  have hle : p ≤ j - i := Nat.le_of_dvd hpos hd
  have h2le : 2 ≤ p := hp.two_le
  have hp2 : p = 2 := by omega
  subst hp2
  omega

/-- An odd prime changes at one offset only. -/
lemma eq_of_mem_E_of_odd {i j p : ℕ} (hi : i < 3) (hj : j < 3) (hp : p ∈ E x y i)
    (hq : p ∈ E x y j) (hodd : p ≠ 2) : i = j := by
  obtain ⟨hpp, hpi⟩ := prime_dvd_of_mem_E hp
  obtain ⟨-, hpj⟩ := prime_dvd_of_mem_E hq
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (offsets_of_dvd_two hi hj h hpp hpi hpj).1 hodd
  · exact h
  · exact absurd (offsets_of_dvd_two hj hi h hpp hpj hpi).1 hodd

/-- At each offset some prime has a larger exponent in `y + i` than in `x + i`. -/
lemma exists_increase (h : IsMatch x y) {i : ℕ} (hi : i < 3) :
    ∃ p ∈ E x y i, (x + i).factorization p < (y + i).factorization p := by
  by_contra hcon
  push_neg at hcon
  have hx0 : x + i ≠ 0 := by have := h.1; omega
  have hy0 : y + i ≠ 0 := by have := h.1; have := h.2.1; omega
  have hle : (y + i).factorization ≤ (x + i).factorization := by
    intro p
    by_cases hpf : p ∈ (y + i).primeFactors
    · have hpx : p ∈ (x + i).primeFactors := by rw [h.2.2 i hi]; exact hpf
      by_cases heq : (x + i).factorization p = (y + i).factorization p
      · exact heq.ge
      · exact hcon p (mem_E.2 ⟨hpx, heq⟩)
    · have : (y + i).factorization p = 0 := by
        by_contra hne
        exact hpf (Nat.support_factorization (y + i) ▸ Finsupp.mem_support_iff.2 hne)
      rw [this]; exact Nat.zero_le _
  have hdvd : y + i ∣ x + i := (Nat.factorization_le_iff_dvd hy0 hx0).1 hle
  have := Nat.le_of_dvd (by omega) hdvd
  have := h.2.1
  omega

/-- If `2 ∣ n` then `n` or `n + 2` has `2`-adic valuation exactly `1`. -/
lemma two_adic_one (n : ℕ) (hn : 2 ∣ n) (hn0 : n ≠ 0) :
    n.factorization 2 = 1 ∨ (n + 2).factorization 2 = 1 := by
  obtain ⟨m, rfl⟩ := hn
  have hm0 : m ≠ 0 := by omega
  rcases Nat.even_or_odd m with hm | hm
  · right
    have hodd : ¬ 2 ∣ m + 1 := by
      rcases hm with ⟨k, rfl⟩; omega
    have e : 2 * m + 2 = 2 * (m + 1) := by ring
    rw [e, Nat.factorization_mul (by norm_num) (by omega)]
    simp [Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hodd]
  · left
    have hodd : ¬ 2 ∣ m := by
      rcases hm with ⟨k, rfl⟩; omega
    rw [Nat.factorization_mul (by norm_num) hm0]
    simp [Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hodd]

/-- The prime `2` cannot have a larger exponent in `y` than in `x` and also in `y + 2` than in
`x + 2`. -/
lemma not_two_increase_both (h : IsMatch x y)
    (h0 : x.factorization 2 < y.factorization 2)
    (h2 : (x + 2).factorization 2 < (y + 2).factorization 2) : False := by
  -- `2` divides `y`, hence `x` (same support), hence `x + 2`
  have hy0 : y ≠ 0 := by have := h.1; have := h.2.1; omega
  have hx0 : x ≠ 0 := by have := h.1; omega
  have h2y : 2 ∣ y := by
    by_contra hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd] at h0
    exact Nat.not_lt_zero _ h0
  have h2x : 2 ∣ x := by
    have hmem : 2 ∈ y.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2y, hy0⟩
    have hsupp := h.2.2 0 (by norm_num)
    simp only [Nat.add_zero] at hsupp
    rw [← hsupp] at hmem
    exact Nat.dvd_of_mem_primeFactors hmem
  have h2x2 : 2 ∣ x + 2 := dvd_add h2x (dvd_refl 2)
  have vx : 1 ≤ x.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hx0).1 h2x
  have vx2 : 1 ≤ (x + 2).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).1 h2x2
  rcases two_adic_one y h2y hy0 with hv | hv
  · omega
  · omega

/-- Every match has at least three primes whose exponents change. -/
theorem three_le_card_S (h : IsMatch x y) : 3 ≤ (S x y).card := by
  obtain ⟨p, hp, hpi⟩ := exists_increase h (i := 0) (by norm_num)
  obtain ⟨q, hq, hqi⟩ := exists_increase h (i := 1) (by norm_num)
  obtain ⟨r, hr, hri⟩ := exists_increase h (i := 2) (by norm_num)
  have hpq : p ≠ q := by
    rintro rfl
    obtain ⟨hpp, hp0⟩ := prime_dvd_of_mem_E hp
    obtain ⟨-, hp1⟩ := prime_dvd_of_mem_E hq
    have := (offsets_of_dvd_two (by norm_num) (by norm_num) (by norm_num : (0:ℕ) < 1) hpp hp0 hp1)
    omega
  have hqr : q ≠ r := by
    rintro rfl
    obtain ⟨hqp, hq1⟩ := prime_dvd_of_mem_E hq
    obtain ⟨-, hq2⟩ := prime_dvd_of_mem_E hr
    have := (offsets_of_dvd_two (by norm_num) (by norm_num) (by norm_num : (1:ℕ) < 2) hqp hq1 hq2)
    omega
  have hpr : p ≠ r := by
    rintro rfl
    obtain ⟨hpp, hp0⟩ := prime_dvd_of_mem_E hp
    obtain ⟨-, hp2⟩ := prime_dvd_of_mem_E hr
    have h2 := (offsets_of_dvd_two (by norm_num) (by norm_num) (by norm_num : (0:ℕ) < 2) hpp hp0 hp2).1
    subst h2
    exact not_two_increase_both h (by simpa using hpi) (by simpa using hri)
  have hsub : ({p, q, r} : Finset ℕ) ⊆ S x y := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [S, Finset.mem_union]
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hq)
    · exact Or.inr hr
  have hcard : ({p, q, r} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]),
      Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
  calc 3 = ({p, q, r} : Finset ℕ).card := hcard.symm
    _ ≤ (S x y).card := Finset.card_le_card hsub

/-- The progression identity: `1/(Rᵢ - 1) = (x+i)/(y-x)` are in arithmetic progression. -/
theorem progression_identity (h : IsMatch x y) :
    let R : ℕ → ℚ := fun i => ((y + i : ℕ) : ℚ) / ((x + i : ℕ) : ℚ)
    2 * R 0 * R 2 - R 0 * R 1 - R 1 * R 2 - R 0 - R 2 + 2 * R 1 = 0 := by
  intro R
  have hx : (0 : ℚ) < x := by exact_mod_cast h.1
  have h0 : ((x + 0 : ℕ) : ℚ) ≠ 0 := by push_cast; linarith
  have h1 : ((x + 1 : ℕ) : ℚ) ≠ 0 := by push_cast; linarith
  have h2 : ((x + 2 : ℕ) : ℚ) ≠ 0 := by push_cast; linarith
  simp only [R]
  field_simp
  push_cast
  ring

/-- The test at a changing odd prime: the ratio at any other offset is `1` modulo `p`. -/
theorem ratio_one_mod_changing (h : IsMatch x y) {i j p : ℕ} (hi : i < 3) (hj : j < 3)
    (hij : i ≠ j) (hp : p ∈ E x y i) (hodd : p ≠ 2) :
    ¬ p ∣ x + j ∧ y + j ≡ x + j [MOD p] := by
  obtain ⟨hpp, hpi⟩ := prime_dvd_of_mem_E hp
  have hgap : p ∣ y - x := dvd_gap h hi (mem_E.1 hp).1
  refine ⟨fun hpj => ?_, ?_⟩
  · rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hodd (offsets_of_dvd_two hi hj hlt hpp hpi hpj).1
    · exact hodd (offsets_of_dvd_two hj hi hlt hpp hpj hpi).1
  · have hxy : x ≤ y := h.2.1.le
    have e : y + j = (x + j) + (y - x) := by omega
    rw [e]
    exact (Nat.modEq_zero_iff_dvd.2 hgap).add_left (x + j) |>.trans (by simp [Nat.ModEq])

end Erdos850
