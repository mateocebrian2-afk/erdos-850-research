import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightPrimeMultiplier

theorem size_three (r : ℤ) (hr : 2 ≤ r) :
    4*r^2-1 > 2*(r-1)*(2*r-1) := by
  nlinarith

theorem size_two (r A : ℤ) (hr : 2 ≤ r) (hA : 2 ≤ A) :
    2*A*r-1 > 2*(r-1)*(A-1) := by
  nlinarith

theorem multiplier_bound (m B L : ℤ) (hB : 0 < B)
    (heq : m*B = L) (hL : 8*B < L) : 8 < m := by
  by_contra! h
  have hh := mul_le_mul_of_nonneg_right h (le_of_lt hB)
  linarith

theorem center_resultant (r A N : ℤ)
    (h1 : N ∣ 2*r - 1) (h2 : N ∣ 4*A*r^2 - 1) :
    N ∣ A - 1 := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  refine ⟨l - A*k*(2*r+1), ?_⟩
  have h3 : 4*A*r^2 - A = N * (A*k*(2*r+1)) := by
    calc
      4*A*r^2 - A = A*(2*r-1)*(2*r+1) := by ring
      _ = N*(A*k*(2*r+1)) := by rw [hk]; ring
  linarith

theorem five_residues : ∀ a b z : Fin 5,
    (a.val = 3 ∨ a.val = 4) →
    (b.val = 3 ∨ b.val = 4) →
    (a.val * z.val^2)%5 = b.val →
    a = b := by decide

theorem five_order_table : ∀ k : Fin 4,
    (2^k.val : ℕ)%5 = 1 → k.val = 0 := by decide

theorem three_order_table : ∀ k : Fin 2,
    (2^k.val : ℕ)%3 = 1 → k.val = 0 := by decide

theorem center_35 : ∀ a b : Fin 2,
    (3^a.val*5^b.val : ℕ)%8 = 7 →
    a.val = 1 ∧ b.val = 1 := by decide

theorem center_35_square : ∀ a b : Fin 2,
    (3^a.val*5^b.val : ℕ)%8 = 1 →
    a.val = 0 ∧ b.val = 0 := by decide

theorem center_37 : ∀ a b : Fin 2,
    (3^a.val*7^b.val : ℕ)%8 = 7 →
    a.val = 0 ∧ b.val = 1 := by decide

theorem center_37_square : ∀ a b : Fin 2,
    (3^a.val*7^b.val : ℕ)%8 = 1 →
    a.val = 0 ∧ b.val = 0 := by decide

theorem center_57 : ∀ a b : Fin 2,
    (5^a.val*7^b.val : ℕ)%8 = 7 →
    a.val = 0 ∧ b.val = 1 := by decide

theorem center_57_square : ∀ a b : Fin 2,
    (5^a.val*7^b.val : ℕ)%8 = 1 →
    a.val = 0 ∧ b.val = 0 := by decide

theorem center_55 : ∀ a b : Fin 2,
    (5^a.val*5^b.val : ℕ)%8 ≠ 7 := by decide

theorem mersenne12 : (2^12-1 : ℕ) = 3^2*5*7*13 := by decide

theorem mersenne20 : 25 ∣ (2^20-1 : ℕ) := by decide

theorem relation12 (X Y r : ℤ)
    (hx : X = 8192*r-1) (hy : Y=2*r-1) :
    X = 4096*Y+4095 := by omega

theorem last_case (A B : ℤ)
    (h : 63*A = 4096*63*B+4095) :
    A=4096*B+65 := by omega

theorem square_nonresidue : ∀ x y : Fin 5,
    (y.val = 2 ∨ y.val = 3) →
    (x.val^2)%5 ≠ y.val := by decide

theorem odd_7_table : ∀ x : Fin 5,
    (x.val = 1 ∨ x.val = 4) →
    (4096*(7*x.val)+65)%5 = 2 ∨
    (4096*(7*x.val)+65)%5 = 3 := by decide

#print axioms size_three
#print axioms size_two
#print axioms multiplier_bound
#print axioms center_resultant
#print axioms five_residues
#print axioms five_order_table
#print axioms three_order_table
#print axioms center_35
#print axioms center_35_square
#print axioms center_37
#print axioms center_37_square
#print axioms center_57
#print axioms center_57_square
#print axioms center_55
#print axioms mersenne12
#print axioms mersenne20
#print axioms relation12
#print axioms last_case
#print axioms square_nonresidue
#print axioms odd_7_table

end RightPrimeMultiplier
