import DualGroup114
import ExponentGroup114
import Mathlib.Data.Nat.Factorization.PrimePow

/-! Exact simultaneous exponent criterion. Each coordinate of either
product group uses the same exponents. -/
namespace Stage114
universe u v
variable {ι : Type*} {G : Type u} {H : Type v} [Fintype ι]
  [CommGroup G] [CommGroup H] [Finite G] [Finite H]

theorem mainGroup114 (x : ι → G) (y : ι → H) (a : G) (b : H) (B : ι → ℕ) :
    (¬ ∃ e : ι → ℕ, (∀ i, B i < e i) ∧
        (∏ i, (x i)^(e i)) = a ∧ (∏ i, (y i)^(e i)) = b) ↔
      ∃ (K : Type (max u v)) (_ : CommGroup K), Finite K ∧ IsCyclic K ∧
        IsPrimePow (Nat.card K) ∧
        ∃ f : G →* K, ∃ g : H →* K, (∀ i, f (x i)=g (y i)) ∧ f a≠g b := by
  simp only [←positiveGroup114 x y a b B,isPrimePow_iff_unique_prime_dvd]
  exact primeDualGroup114 x y a b

end Stage114
