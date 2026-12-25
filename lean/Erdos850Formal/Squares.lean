import Erdos850Formal.Basic
import Erdos850Formal.Stormer

/-!
# At most one of the three ratios is a square

For a match `x < y`, call offset `i` *square* when every prime has exponents of the same parity
in `x + i` and `y + i`, that is, `(y + i) / (x + i)` is the square of a rational. Two square offsets
`i < j` would give two numbers `u ^ 2 - 1` and `v ^ 2 - 1` (`u < v`) with the same prime factors
and the same exponent parities. Both are then `d · a²` and `d · b²` for one non-square `d` with
every prime of `a` and `b` dividing `d`, and Størmer's theorem forces `u = v`.

The exact congruence sieve rejects every residue vector in which two offsets have only even
digits; `not_two_square` is the statement that justifies this.
-/

namespace Erdos850

open Finset

/-- The largest `s` with `s ^ 2 ∣ n` that keeps every prime of `n` in the quotient. -/
def sqPart (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p ^ ((n.factorization p - 1) / 2)

/-- `n / sqPart n ^ 2`: each prime of `n` with exponent `1` (odd) or `2` (even). -/
def core (n : ℕ) : ℕ := n / sqPart n ^ 2

lemma sqPart_ne_zero (n : ℕ) : sqPart n ≠ 0 := by
  unfold sqPart
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma factorization_sqPart (n p : ℕ) :
    (sqPart n).factorization p = (n.factorization p - 1) / 2 := by
  unfold sqPart
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  rw [Finset.sum_apply']
  simp_rw [Nat.factorization_pow]
  by_cases hp : p ∈ n.primeFactors
  · rw [Finset.sum_eq_single p]
    · simp [(Nat.prime_of_mem_primeFactors hp).factorization]
    · intro q hq hqp
      simp [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply, hqp]
    · intro h; exact absurd hp h
  · rw [Finset.sum_eq_zero]
    · have : n.factorization p = 0 := by
        by_contra h
        exact hp (Nat.support_factorization n ▸ Finsupp.mem_support_iff.2 h)
      simp [this]
    · intro q hq
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      simp [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply, hqp]

lemma sqPart_sq_dvd {n : ℕ} (hn : n ≠ 0) : sqPart n ^ 2 ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ (sqPart_ne_zero n)) hn]
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, factorization_sqPart, smul_eq_mul]
  omega

lemma core_mul_sqPart {n : ℕ} (hn : n ≠ 0) : core n * sqPart n ^ 2 = n :=
  Nat.div_mul_cancel (sqPart_sq_dvd hn)

lemma core_ne_zero {n : ℕ} (hn : n ≠ 0) : core n ≠ 0 := by
  intro h
  have := core_mul_sqPart hn
  rw [h, zero_mul] at this
  exact hn this.symm

lemma factorization_core {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    (core n).factorization p = n.factorization p - 2 * ((n.factorization p - 1) / 2) := by
  unfold core
  rw [Nat.factorization_div (sqPart_sq_dvd hn), Finsupp.tsub_apply, Nat.factorization_pow,
    Finsupp.smul_apply, factorization_sqPart, smul_eq_mul]

lemma factorization_eq_zero_iff' {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    n.factorization p = 0 ↔ ¬ p ∣ n := by
  constructor
  · intro h hd
    have := (hp.dvd_iff_one_le_factorization hn).1 hd
    omega
  · exact Nat.factorization_eq_zero_of_not_dvd

/-- Numbers with the same prime factors and the same exponent parities have the same core. -/
lemma core_eq_core {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hpf : n.primeFactors = m.primeFactors)
    (hpar : ∀ p, n.factorization p % 2 = m.factorization p % 2) : core n = core m := by
  apply Nat.eq_of_factorization_eq (core_ne_zero hn) (core_ne_zero hm)
  intro p
  rw [factorization_core hn, factorization_core hm]
  have hpar := hpar p
  by_cases hp : p.Prime
  · have hz : n.factorization p = 0 ↔ m.factorization p = 0 := by
      rw [factorization_eq_zero_iff' hn hp, factorization_eq_zero_iff' hm hp]
      have : p ∈ n.primeFactors ↔ p ∈ m.primeFactors := by rw [hpf]
      simp only [Nat.mem_primeFactors, hp, true_and, ne_eq, hn, hm, not_false_eq_true,
        and_true] at this
      exact not_congr this
    rcases Nat.eq_zero_or_pos (n.factorization p) with h | h
    · have := hz.1 h; omega
    · have : m.factorization p ≠ 0 := fun h' => by have := hz.2 h'; omega
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Every prime factor of `sqPart n` divides `core n`. -/
lemma dvd_core_of_dvd_sqPart {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hqs : q ∣ sqPart n) :
    q ∣ core n := by
  have h1 := (hq.dvd_iff_one_le_factorization (sqPart_ne_zero n)).1 hqs
  rw [factorization_sqPart] at h1
  rw [hq.dvd_iff_one_le_factorization (core_ne_zero hn), factorization_core hn]
  omega

/-- If `n` is not a square, neither is its core. -/
lemma core_not_square {n : ℕ} (hn : n ≠ 0) (hsq : ¬ IsSquare n) : ¬ IsSquare (core n) := by
  rintro ⟨c, hc⟩
  apply hsq
  refine ⟨c * sqPart n, ?_⟩
  calc n = core n * sqPart n ^ 2 := (core_mul_sqPart hn).symm
    _ = c * sqPart n * (c * sqPart n) := by rw [hc]; ring

/-- `u ^ 2 - 1` is not a square for `u ≥ 2`. -/
lemma sq_sub_one_not_square {u : ℕ} (hu : 2 ≤ u) : ¬ IsSquare (u ^ 2 - 1) := by
  rintro ⟨w, hw⟩
  have h1 : 1 ≤ u ^ 2 := Nat.one_le_pow _ _ (by omega)
  rcases Nat.lt_or_ge w u with h | h
  · have : w ≤ u - 1 := by omega
    have : w * w ≤ (u - 1) * (u - 1) := Nat.mul_le_mul this this
    have e : (u - 1) * (u - 1) + 2 * u = u ^ 2 + 1 := by
      cases u with
      | zero => omega
      | succ k => simp [Nat.succ_sub_one]; ring
    omega
  · have : u * u ≤ w * w := Nat.mul_le_mul h h
    have : u ^ 2 = u * u := by ring
    omega

/-- Størmer's theorem in the form used here: `u ^ 2 - 1` and `v ^ 2 - 1` with `2 ≤ u < v` cannot
have the same prime factors and the same exponent parities. -/
theorem stormer_pair {u v : ℕ} (hu : 2 ≤ u) (huv : u < v)
    (hpf : (u ^ 2 - 1).primeFactors = (v ^ 2 - 1).primeFactors)
    (hpar : ∀ p, (u ^ 2 - 1).factorization p % 2 = (v ^ 2 - 1).factorization p % 2) : False := by
  have hv : 2 ≤ v := by omega
  have hn : u ^ 2 - 1 ≠ 0 := by
    have : 4 ≤ u ^ 2 := by nlinarith
    omega
  have hm : v ^ 2 - 1 ≠ 0 := by
    have : 4 ≤ v ^ 2 := by nlinarith
    omega
  set d := core (u ^ 2 - 1) with hd
  have hd' : core (v ^ 2 - 1) = d := (core_eq_core hn hm hpf hpar).symm
  have hd0 : 0 < (d : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (core_ne_zero hn)
  have hds : ¬ IsSquare (d : ℤ) := by
    rw [Int.isSquare_natCast_iff]
    exact core_not_square hn (sq_sub_one_not_square hu)
  have pell : ∀ w : ℕ, 2 ≤ w → core (w ^ 2 - 1) = d →
      ((w : ℤ)) ^ 2 - (d : ℤ) * ((sqPart (w ^ 2 - 1) : ℕ) : ℤ) ^ 2 = 1 := by
    intro w hw hdw
    have hw0 : w ^ 2 - 1 ≠ 0 := by
      have : 4 ≤ w ^ 2 := by nlinarith
      omega
    have h := core_mul_sqPart hw0
    rw [hdw] at h
    have h1 : 1 ≤ w ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : ((d * sqPart (w ^ 2 - 1) ^ 2 : ℕ) : ℤ) = ((w ^ 2 - 1 : ℕ) : ℤ) := by rw [h]
    push_cast [Nat.cast_sub h1] at this
    linarith
  have hprimes : ∀ w : ℕ, 2 ≤ w → core (w ^ 2 - 1) = d → ∀ q : ℕ, q.Prime →
      (q : ℤ) ∣ ((sqPart (w ^ 2 - 1) : ℕ) : ℤ) → (q : ℤ) ∣ (d : ℤ) := by
    intro w hw hdw q hq hqs
    have hw0 : w ^ 2 - 1 ≠ 0 := by
      have : 4 ≤ w ^ 2 := by nlinarith
      omega
    have := dvd_core_of_dvd_sqPart hw0 hq (by exact_mod_cast hqs)
    rw [hdw] at this
    exact_mod_cast this
  have := Stormer.pell_x_unique_of_dvd hd0 hds (u := u) (v := v)
    (a := (sqPart (u ^ 2 - 1) : ℤ)) (b := (sqPart (v ^ 2 - 1) : ℤ))
    (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast Nat.pos_of_ne_zero (sqPart_ne_zero _))
    (by exact_mod_cast (show 0 < v by omega)) (by exact_mod_cast Nat.pos_of_ne_zero (sqPart_ne_zero _))
    (pell u hu rfl) (pell v hv hd') (hprimes u hu rfl) (hprimes v hv hd')
  have : u = v := by exact_mod_cast this
  omega

variable {x y : ℕ}

lemma primeFactors_eq_of_match (h : IsMatch x y) {i : ℕ} (hi : i < 3) :
    (x + i).primeFactors = (y + i).primeFactors := h.2.2 i hi

/-- Two products with matching factors have matching prime factors and parities. -/
lemma pf_par_mul {a b a' b' : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (hpa : a.primeFactors = a'.primeFactors) (hpb : b.primeFactors = b'.primeFactors)
    (hqa : ∀ p, a.factorization p % 2 = a'.factorization p % 2)
    (hqb : ∀ p, b.factorization p % 2 = b'.factorization p % 2) :
    (a * b).primeFactors = (a' * b').primeFactors ∧
    ∀ p, (a * b).factorization p % 2 = (a' * b').factorization p % 2 := by
  refine ⟨by rw [Nat.primeFactors_mul ha hb, Nat.primeFactors_mul ha' hb', hpa, hpb], fun p => ?_⟩
  rw [Nat.factorization_mul ha hb, Nat.factorization_mul ha' hb']
  simp only [Finsupp.add_apply]
  have := hqa p; have := hqb p
  omega

/-- **At most one ratio is a square.** -/
theorem not_two_square (h : IsMatch x y) {i j : ℕ} (hij : i < j) (hj : j < 3)
    (hsi : SquareAt x y i) (hsj : SquareAt x y j) : False := by
  have hx := h.1
  have hxy := h.2.1
  have hi : i < 3 := by omega
  have ne : ∀ t : ℕ, x + t ≠ 0 := fun t => by omega
  have ne' : ∀ t : ℕ, y + t ≠ 0 := fun t => by omega
  have four : (4 : ℕ).primeFactors = (4 : ℕ).primeFactors ∧
      ∀ p, (4 : ℕ).factorization p % 2 = (4 : ℕ).factorization p % 2 := ⟨rfl, fun _ => rfl⟩
  rcases (show (i = 0 ∧ j = 2) ∨ j = i + 1 by omega) with ⟨rfl, rfl⟩ | rfl
  · -- x (x + 2) = (x + 1)² - 1
    obtain ⟨hpf, hpar⟩ := pf_par_mul (ne 0) (ne 2) (ne' 0) (ne' 2)
      (primeFactors_eq_of_match h (by norm_num)) (primeFactors_eq_of_match h (by norm_num))
      hsi hsj
    have ex : (x + 0) * (x + 2) = (x + 1) ^ 2 - 1 := by
      have : (x + 1) ^ 2 = (x + 0) * (x + 2) + 1 := by ring
      omega
    have ey : (y + 0) * (y + 2) = (y + 1) ^ 2 - 1 := by
      have : (y + 1) ^ 2 = (y + 0) * (y + 2) + 1 := by ring
      omega
    rw [ex, ey] at hpf hpar
    exact stormer_pair (by omega) (by omega) hpf hpar
  · -- 4 (x + i)(x + i + 1) = (2 (x + i) + 1)² - 1
    obtain ⟨hpf1, hpar1⟩ := pf_par_mul (ne i) (ne (i + 1)) (ne' i) (ne' (i + 1))
      (primeFactors_eq_of_match h hi) (primeFactors_eq_of_match h hj) hsi hsj
    obtain ⟨hpf, hpar⟩ := pf_par_mul (by norm_num) (Nat.mul_ne_zero (ne i) (ne (i + 1)))
      (by norm_num) (Nat.mul_ne_zero (ne' i) (ne' (i + 1))) four.1 hpf1 four.2 hpar1
    have ex : 4 * ((x + i) * (x + (i + 1))) = (2 * (x + i) + 1) ^ 2 - 1 := by
      have : (2 * (x + i) + 1) ^ 2 = 4 * ((x + i) * (x + (i + 1))) + 1 := by ring
      omega
    have ey : 4 * ((y + i) * (y + (i + 1))) = (2 * (y + i) + 1) ^ 2 - 1 := by
      have : (2 * (y + i) + 1) ^ 2 = 4 * ((y + i) * (y + (i + 1))) + 1 := by ring
      omega
    rw [ex, ey] at hpf hpar
    exact stormer_pair (by omega) (by omega) hpf hpar

end Erdos850
