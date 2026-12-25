import Erdos850Formal.SieveSound

/-!
# Main results

* `three_le_card_S` (in `Basic`): every match has at least three changing primes;
* `max_S_ge_29`: every match has a changing prime `p ≥ 29`;
* `erdos850_changing_prime_ge_29`: the same statement for any two distinct natural numbers with
  the same prime factors at offsets `0, 1, 2`, stated without any of the definitions of this
  development.

The computation is `allSmallSetsExcluded_true`, checked by `native_decide`, which runs the
compiled program and so trusts the Lean compiler in addition to the kernel.
-/

namespace Erdos850

open Sieve

/-- The primes up to `23`. -/
def P23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

/-- The chain of periods `2, 4, 12, 60, 180, 360, 720, 1440, 15840`, by successive factors. -/
def chain29 : List ℕ := [2, 2, 3, 5, 3, 2, 2, 2, 11]

/-- Every set of at least three primes up to `23` is excluded by the sieve. -/
def allSmallSetsExcluded : Bool :=
  P23.sublists.all fun l => l.length < 3 || checkSet l chain29 true

theorem allSmallSetsExcluded_true : allSmallSetsExcluded = true := by native_decide

lemma prime_of_mem_S {x y p : ℕ} (hp : p ∈ S x y) : p.Prime := by
  simp only [S, Finset.mem_union] at hp
  rcases hp with (h | h) | h <;> exact (prime_dvd_of_mem_E h).1

/-- **Every match has a changing prime `p ≥ 29`.** -/
theorem max_S_ge_29 {x y : ℕ} (h : IsMatch x y) : ∃ p ∈ S x y, 29 ≤ p := by
  by_contra hcon
  push_neg at hcon
  set l := P23.filter (· ∈ S x y) with hl_def
  have hl : ∀ p, p ∈ l ↔ p ∈ S x y := by
    intro p
    simp only [l, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun hp => ⟨?_, hp⟩⟩
    have hpp := prime_of_mem_S hp
    have h29 := hcon p hp
    interval_cases p <;> first | (simp [P23]; done) | (exact absurd hpp (by decide))
  have hnd : l.Nodup := List.Nodup.filter _ (by decide)
  have hlen : 3 ≤ l.length := by
    have e : l.toFinset = S x y := by ext p; simp [hl]
    rw [← List.toFinset_card_of_nodup hnd, e]
    exact three_le_card_S h
  have hsub : l ∈ P23.sublists := List.mem_sublists.2 (List.filter_sublist)
  have hall := allSmallSetsExcluded_true
  unfold allSmallSetsExcluded at hall
  rw [List.all_eq_true] at hall
  have := hall l hsub
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h3 | hc
  · omega
  · exact checkSet_sound hc h hl

/-- Distinct numbers with equal prime factors at offsets `0, 1, 2` give a match. -/
lemma isMatch_of_ne {x y : ℕ} (hne : x ≠ y) (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors) :
    IsMatch (min x y) (max x y) := by
  have pos : ∀ a b : ℕ, a ≠ b → (a + 1).primeFactors = (b + 1).primeFactors →
      (a + 2).primeFactors = (b + 2).primeFactors → a = 0 → False := by
    intro a b hab ha1 ha2 ha
    subst ha
    have hb1 : (b + 1).primeFactors = ∅ := by rw [← ha1]; simp
    have : b + 1 = 1 := by
      rcases Nat.primeFactors_eq_empty.1 hb1 with h | h <;> omega
    have hb : b = 0 := by omega
    exact hab hb.symm
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    refine ⟨Nat.pos_of_ne_zero fun hx => pos x y hne h1 h2 hx, hlt, fun i hi => ?_⟩
    interval_cases i <;> simpa
  · rw [min_eq_right hlt.le, max_eq_left hlt.le]
    refine ⟨Nat.pos_of_ne_zero fun hy => pos y x hne.symm h1.symm h2.symm hy, hlt,
      fun i hi => ?_⟩
    interval_cases i <;> simp [h0, h1, h2]

/-- **Erdős 850, a changing prime of size at least 29.** If `x ≠ y` and `x + i`, `y + i` have the
same prime factors for `i = 0, 1, 2`, then some prime `p ≥ 29` has different exponents in `x + i`
and `y + i` for some `i ≤ 2`. -/
theorem erdos850_changing_prime_ge_29 (x y : ℕ) (hne : x ≠ y)
    (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors) :
    ∃ p, p.Prime ∧ 29 ≤ p ∧ ∃ i ≤ 2, (x + i).factorization p ≠ (y + i).factorization p := by
  obtain ⟨p, hp, h29⟩ := max_S_ge_29 (isMatch_of_ne hne h0 h1 h2)
  refine ⟨p, prime_of_mem_S hp, h29, ?_⟩
  simp only [S, Finset.mem_union] at hp
  have key : ∀ i, i < 3 → p ∈ E (min x y) (max x y) i →
      (x + i).factorization p ≠ (y + i).factorization p := by
    intro i _ hE
    have := (mem_E.1 hE).2
    rcases le_total x y with hxy | hxy
    · rwa [min_eq_left hxy, max_eq_right hxy] at this
    · rw [min_eq_right hxy, max_eq_left hxy] at this
      exact fun e => this e.symm
  rcases hp with (h | h) | h
  · exact ⟨0, by norm_num, key 0 (by norm_num) h⟩
  · exact ⟨1, by norm_num, key 1 (by norm_num) h⟩
  · exact ⟨2, le_refl 2, key 2 (by norm_num) h⟩

end Erdos850

#print axioms Erdos850.erdos850_changing_prime_ge_29
#print axioms Erdos850.three_le_card_S
#print axioms Erdos850.not_two_square
#print axioms Erdos850.Sieve.checkSet_sound
