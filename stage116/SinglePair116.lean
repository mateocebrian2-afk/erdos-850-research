import TotPair116

/-! One exterior prime at arbitrary precision. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 4096

theorem singlePair116 {p : ℕ} (hp : p=47 ∨ p=139) :
    (∀ k : ℕ, 0<k → ∃ z : ℕ, layer114 16777217 1 ((pool114 16777217 1)^k*p) z) ↔
    (∀ h : ℕ, 0<h → ∃ z : ℕ, ∀ d : ℕ, layer114 16777217 1 ((pool114 16777217 1)^h*p^d) z) := by
  apply single116 (by decide) (by decide) (by decide) (by decide) (by decide) (dvd_refl _)
    (by rcases hp with rfl|rfl <;> decide) (by rcases hp with rfl|rfl <;> decide)
  · rw [totPair116]
    rcases hp with rfl|rfl <;> decide
  intro q hq hqd
  change q∣2^24*(5*6710887) at hqd
  have h : q=2 ∨ q=5 ∨ q=6710887 := by
    rcases hq.dvd_mul.mp hqd with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
    exact Or.inr ((hq.dvd_mul.mp h).imp
      (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
      (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 6710887)).mp)
  rcases h with rfl|rfl|rfl <;> rcases hp with rfl|rfl <;> decide

end Stage116
