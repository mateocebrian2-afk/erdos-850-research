import Std
namespace Stage45
-- These are implications of the saved computational frontier, not a proof of its exclusions.
theorem residueDivides (A B : Nat)
    (h : A=10080 ∨ A=15120 ∨ A=20160 ∨ A=30240 ∨ A=60480)
    (hd : A ∣ B) : 10080 ∣ B ∨ 15120 ∣ B := by
  have hA : 10080 ∣ A ∨ 15120 ∣ A := by
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hA with hA | hA
  · exact Or.inl (Nat.dvd_trans hA hd)
  · exact Or.inr (Nat.dvd_trans hA hd)

theorem capImpossible (A v : Nat) (hA : 10^12 ≤ A)
    (hv : 0 < v) (hc : A*v < 10^12) : False := by
  have h : A*1 ≤ A*v := Nat.mul_le_mul_left A (by omega)
  simp only [Nat.mul_one] at h
  omega
end Stage45
#print axioms Stage45.residueDivides
#print axioms Stage45.capImpossible
