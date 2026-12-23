import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Bridge: the explicit abc inequality `AbcInequalityRationals.Statement` and Erdős problem 850

Erdős problem 850 asks for distinct `x, y` such that `x + i` and `y + i` have the same prime factors
for `i = 0, 1, 2`. This file proves, from the explicit abc inequality published by L. Alpöge on
7 December 2026 (`AbcInequalityRationals.Statement`, taken as a hypothesis), that every such pair has
`x + 1 < T` and `y + 1 < T`, where `T = (tower 3 102)^2 = 2^(2^(2^102 + 1))`. So there are only finitely
many pairs, and the Formal Conjectures statement `Erdos850.erdos_850` is equivalent to a search below `T`.
The bound also holds for the one-sided condition "every prime of `y + i` divides `x + i`" with `x < y`.

The argument: every prime of `y (y + 1) (y + 2)` divides `y - x`, so `rad(y (y + 1) (y + 2)) ≤ y - x < y + 1`.
Apply the inequality with `ε = 1/2` to the coprime triple `y (y + 2) + 1 = (y + 1)^2`.

The file imports only Mathlib (Lean v4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, as in the
Lean proofs of Alpöge's statements). A bridge relates statements and checks no proof of its hypothesis.

* `AbcInequalityRationals`: copy of `statements/AbcInequalityRationals.lean` from
  https://github.com/AndrewVSutherland/alpoge-anon-claude (commit `d4095ec`, file sha256
  `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af`), without its import line, without its
  placeholder `theorem statement : Statement := sorry`, and without the line
  `open NumberField Height IsDedekindDomain Real Module`, which opens namespaces that the imports here do not
  define; no declaration of the file uses it. Every definition is otherwise unchanged.
* `FC.Erdos850.erdos_850_statement`: the statement of `Erdos850.erdos_850` from
  https://github.com/google-deepmind/formal-conjectures (commit `9212377`,
  `FormalConjectures/ErdosProblems/850.lean`, sha256
  `ded4750e6f747320683510751c2bb51a1b96d34eb3cd40c35d953563dd5a7b4e`), as a `def … : Prop`.
-/

section StatementCopy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRationals

section

namespace AbcStatement

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

end AbcStatement

end

section

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

end

section

namespace AbcStatement

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

end

def Statement : Prop :=
  AbcStatement.AbcInequality

end AbcInequalityRationals

end StatementCopy

namespace FC.Erdos850

/--
Can there exist two distinct integers $x$ and $y$ such that $x,y$ have the same prime factors,
$x+1,y+1$ have the same prime factors, and $x+2,y+2$ also have the same prime factors?
(Statement of `Erdos850.erdos_850` in Formal Conjectures.)
-/
def erdos_850_statement : Prop :=
  ∃ x y : ℕ, x ≠ y ∧ x.primeFactors = y.primeFactors
    ∧ (x + 1).primeFactors = (y + 1).primeFactors
    ∧ (x + 2).primeFactors = (y + 2).primeFactors

end FC.Erdos850

namespace Erdos850AbcBridge

open AbcInequalityRationals AbcInequalityRationals.AbcStatement

theorem tower_succ_pos (h x : ℕ) : 0 < tower (h + 1) x := by
  simp only [tower]
  exact Nat.two_pow_pos _

theorem tower_three (x : ℕ) : tower 3 x = 2 ^ 2 ^ 2 ^ x := by
  simp only [tower]

/-- `(tower 3 x)^2 = 2^(2^(2^x + 1))`; for `x = 102` this is the bound `T` of the main theorem. -/
theorem tower_three_sq (x : ℕ) : tower 3 x ^ 2 = 2 ^ 2 ^ (2 ^ x + 1) := by
  rw [tower_three, ← Nat.pow_mul, ← Nat.pow_succ]

/-- The bound `T = (tower 3 102)^2` written as a power of two (an instance of `tower_three_sq`, so nothing is
evaluated). -/
theorem tower_sq_eq : tower 3 102 ^ 2 = 2 ^ 2 ^ (2 ^ 102 + 1) :=
  tower_three_sq 102

/-- If `x < y` and every prime of `y + i` divides `x + i` (`i = 0, 1, 2`), every prime of
`y (y + 2) · 1 · (y (y + 2) + 1)` divides `y - x`. -/
theorem primeFactors_subset {x y : ℕ} (hxy : x < y)
    (h0 : y.primeFactors ⊆ x.primeFactors) (h1 : (y + 1).primeFactors ⊆ (x + 1).primeFactors)
    (h2 : (y + 2).primeFactors ⊆ (x + 2).primeFactors) :
    (y * (y + 2) * 1 * (y * (y + 2) + 1)).primeFactors ⊆ (y - x).primeFactors := by
  intro p hp
  obtain ⟨pp, hdvd, -⟩ := Nat.mem_primeFactors.1 hp
  refine Nat.mem_primeFactors.2 ⟨pp, ?_, by omega⟩
  have fin : ∀ a b : ℕ, p ∣ a → p ∣ b → a - b = y - x → p ∣ y - x := by
    intro a b ha hb hab
    rw [← hab]
    exact Nat.dvd_sub ha hb
  have hsq : y * (y + 2) * 1 * (y * (y + 2) + 1) = y * (y + 2) * ((y + 1) * (y + 1)) := by ring
  rw [hsq] at hdvd
  rcases (Nat.Prime.dvd_mul pp).1 hdvd with h | h
  · rcases (Nat.Prime.dvd_mul pp).1 h with h | h
    · exact fin y x h (Nat.dvd_of_mem_primeFactors (h0 (Nat.mem_primeFactors.2 ⟨pp, h, by omega⟩))) rfl
    · exact fin (y + 2) (x + 2) h
        (Nat.dvd_of_mem_primeFactors (h2 (Nat.mem_primeFactors.2 ⟨pp, h, by omega⟩))) (by omega)
  · have h' : p ∣ y + 1 := by
      rcases (Nat.Prime.dvd_mul pp).1 h with h | h <;> exact h
    exact fin (y + 1) (x + 1) h'
      (Nat.dvd_of_mem_primeFactors (h1 (Nat.mem_primeFactors.2 ⟨pp, h', by omega⟩))) (by omega)

/-- Under the same hypotheses, `rad(y (y + 1) (y + 2)) ≤ y - x`. -/
theorem naturalRadical_le {x y : ℕ} (hxy : x < y)
    (h0 : y.primeFactors ⊆ x.primeFactors) (h1 : (y + 1).primeFactors ⊆ (x + 1).primeFactors)
    (h2 : (y + 2).primeFactors ⊆ (x + 2).primeFactors) :
    naturalRadical (y * (y + 2) * 1 * (y * (y + 2) + 1)) ≤ y - x := by
  apply Nat.le_of_dvd (by omega)
  unfold naturalRadical
  exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (primeFactors_subset hxy h0 h1 h2)).trans
    (Nat.prod_primeFactors_dvd _)

/-- **Main bound.** If `x < y` and every prime of `y + i` divides `x + i` for `i = 0, 1, 2`, then
`y + 1 < (tower 3 102)^2 = 2^(2^(2^102 + 1))`. -/
theorem lt_bound_of_abc (habc : AbcInequalityRationals.Statement) {x y : ℕ} (hxy : x < y)
    (h0 : y.primeFactors ⊆ x.primeFactors) (h1 : (y + 1).primeFactors ⊆ (x + 1).primeFactors)
    (h2 : (y + 2).primeFactors ⊆ (x + 2).primeFactors) :
    y + 1 < tower 3 102 ^ 2 := by
  have hy : 0 < y := by omega
  have ha : 0 < y * (y + 2) := Nat.mul_pos hy (by omega)
  -- the abc inequality with `n = 1`, i.e. `ε = 1/2` and `K = tower 3 102`
  have key := habc 1 (y * (y + 2)) 1 (y * (y + 2) + 1) ha Nat.one_pos (Nat.coprime_one_right _) rfl
  have e1 : (1 : ℝ) + 1 / (((1 : ℕ) : ℝ) + 1) = 3 / 2 := by norm_num
  have e2 : 12 * 1 + 90 = 102 := by norm_num
  rw [e1, e2] at key
  set K : ℝ := ((tower 3 102 : ℕ) : ℝ) with hK
  set r : ℝ := (naturalRadical (y * (y + 2) * 1 * (y * (y + 2) + 1)) : ℝ) with hr_def
  set t : ℝ := (y : ℝ) + 1 with ht
  have K_pos : 0 < K := by
    rw [hK]
    exact_mod_cast tower_succ_pos 2 102
  have t_pos : 0 < t := add_pos_of_nonneg_of_pos (Nat.cast_nonneg y) one_pos
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hr : r < t := by
    have hle := naturalRadical_le hxy h0 h1 h2
    have hlt : naturalRadical (y * (y + 2) * 1 * (y * (y + 2) + 1)) < y + 1 := by omega
    rw [hr_def, ht]
    exact_mod_cast hlt
  have hc : (((y * (y + 2) + 1 : ℕ)) : ℝ) = t ^ 2 := by
    rw [ht]
    push_cast
    ring
  rw [hc] at key
  have h32 : r ^ ((3 : ℝ) / 2) < t ^ ((3 : ℝ) / 2) := Real.rpow_lt_rpow hr0 hr (by norm_num)
  have hsplit : t ^ 2 = t ^ ((3 : ℝ) / 2) * t ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add t_pos, show (3 : ℝ) / 2 + 1 / 2 = 2 by norm_num, Real.rpow_two]
  have hlt : t ^ ((3 : ℝ) / 2) * t ^ ((1 : ℝ) / 2) < t ^ ((3 : ℝ) / 2) * K := by
    calc t ^ ((3 : ℝ) / 2) * t ^ ((1 : ℝ) / 2) = t ^ 2 := hsplit.symm
      _ ≤ K * r ^ ((3 : ℝ) / 2) := key
      _ < K * t ^ ((3 : ℝ) / 2) := mul_lt_mul_of_pos_left h32 K_pos
      _ = t ^ ((3 : ℝ) / 2) * K := mul_comm _ _
  have hhalf : t ^ ((1 : ℝ) / 2) < K := lt_of_mul_lt_mul_left hlt (Real.rpow_nonneg t_pos.le _)
  have hsq : t < K ^ 2 := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg t_pos.le _) hhalf (by norm_num : (0 : ℝ) < 2)
    rwa [← Real.rpow_mul t_pos.le, show (1 : ℝ) / 2 * 2 = 1 by norm_num, Real.rpow_one,
      Real.rpow_two] at h
  rw [ht, hK] at hsq
  exact_mod_cast hsq

/-- Both members of an Erdős 850 pair are below the bound. -/
theorem pair_lt_bound (habc : AbcInequalityRationals.Statement) {x y : ℕ} (hne : x ≠ y)
    (h0 : x.primeFactors = y.primeFactors) (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors) :
    x + 1 < tower 3 102 ^ 2 ∧ y + 1 < tower 3 102 ^ 2 := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hy := lt_bound_of_abc habc h (fun p hp => by rwa [h0]) (fun p hp => by rwa [h1])
      (fun p hp => by rwa [h2])
    exact ⟨lt_trans (Nat.succ_lt_succ h) hy, hy⟩
  · have hx := lt_bound_of_abc habc h (fun p hp => by rwa [← h0]) (fun p hp => by rwa [← h1])
      (fun p hp => by rwa [← h2])
    exact ⟨hx, lt_trans (Nat.succ_lt_succ h) hx⟩

/-- The set of Erdős 850 pairs is finite. -/
theorem erdos_850_pairs_finite (habc : AbcInequalityRationals.Statement) :
    {p : ℕ × ℕ | p.1 ≠ p.2 ∧ p.1.primeFactors = p.2.primeFactors ∧
      (p.1 + 1).primeFactors = (p.2 + 1).primeFactors ∧
      (p.1 + 2).primeFactors = (p.2 + 2).primeFactors}.Finite := by
  -- the bound is kept abstract, so that no tactic tries to evaluate it
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ x y : ℕ, x ≠ y → x.primeFactors = y.primeFactors →
      (x + 1).primeFactors = (y + 1).primeFactors → (x + 2).primeFactors = (y + 2).primeFactors →
      x + 1 < B ∧ y + 1 < B :=
    ⟨tower 3 102 ^ 2, fun x y hne h0 h1 h2 => pair_lt_bound habc hne h0 h1 h2⟩
  apply (Finset.range B ×ˢ Finset.range B).finite_toSet.subset
  rintro ⟨x, y⟩ ⟨hne, h0, h1, h2⟩
  obtain ⟨hx, hy⟩ := hB x y hne h0 h1 h2
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  exact ⟨lt_trans (Nat.lt_succ_self x) hx, lt_trans (Nat.lt_succ_self y) hy⟩

/-- Erdős 850 (Formal Conjectures form) is equivalent to a search below `(tower 3 102)^2`. -/
theorem erdos_850_iff_bounded (habc : AbcInequalityRationals.Statement) :
    FC.Erdos850.erdos_850_statement ↔
      ∃ x < tower 3 102 ^ 2, ∃ y < tower 3 102 ^ 2, x ≠ y ∧ x.primeFactors = y.primeFactors
        ∧ (x + 1).primeFactors = (y + 1).primeFactors
        ∧ (x + 2).primeFactors = (y + 2).primeFactors := by
  constructor
  · rintro ⟨x, y, hne, h0, h1, h2⟩
    obtain ⟨hx, hy⟩ := pair_lt_bound habc hne h0 h1 h2
    exact ⟨x, lt_trans (Nat.lt_succ_self x) hx, y, lt_trans (Nat.lt_succ_self y) hy, hne, h0, h1, h2⟩
  · rintro ⟨x, -, y, -, h⟩
    exact ⟨x, y, h⟩

end Erdos850AbcBridge

#print axioms Erdos850AbcBridge.lt_bound_of_abc
#print axioms Erdos850AbcBridge.erdos_850_pairs_finite
#print axioms Erdos850AbcBridge.erdos_850_iff_bounded
#print axioms Erdos850AbcBridge.tower_sq_eq
