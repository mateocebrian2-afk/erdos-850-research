import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace SixSupportM1

-- The two inequalities from the radical of the other endpoint and center.
theorem height_obstruction (r U z N : ℤ)
    (hr : 3 ≤ r) (hU : 4 ≤ U) (hz : r*r ≤ z)
    (hN : N = U*z-1) (hbound : 4*N ≤ (r+1)*(2*r+1)) : False := by
  have hr0 : 0 ≤ r := by omega
  have hrr : 0 ≤ r*r := mul_nonneg hr0 hr0
  have hz0 : 0 ≤ z := le_trans hrr hz
  have hprod : 0 ≤ (U-4)*z := mul_nonneg (by omega) hz0
  have hs : 0 ≤ (r-3)*(r-3) := mul_self_nonneg _
  nlinarith

-- A squarefree gap forces at least one exponent to be 1 at each prime.
-- Once the two lower exponents are known to be 1, the common center
-- divides its own quotient at the upper center, giving this obstruction.
theorem center_obstruction (r B W : ℤ)
    (hr : 3 ≤ r) (hB : 1 < B)
    (hW : W = 2*r+1) (hbound : 4*B ≤ r+1)
    (hd : W ∣ 1+2*r*B) : False := by
  obtain ⟨k, hk⟩ := hd
  have hpos : 0 < W := by omega
  have hsmall : B-1 < W := by omega
  have heq : B-1 = W*(B-k) := by
    calc
      B-1 = W*B - (1+2*r*B) := by rw [hW]; ring
      _ = W*(B-k) := by rw [hk]; ring
  by_cases hn : B-k ≤ 0
  · have h := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hn
    omega
  · have h : 0 ≤ W*(B-k-1) := mul_nonneg (le_of_lt hpos) (by omega)
    nlinarith

-- Explicit table: a variable parity bit gives the residue of an odd power.
def powBit (r : Fin 8) (b : Bool) : Fin 8 := if b then r else 1

-- 3 and 5 must both have odd exponent to give 7, and both even to give 1.
theorem center_35 : ∀ a b c d : Bool,
    powBit 3 a * powBit 5 b = 7 →
    powBit 3 c * powBit 5 d = 1 →
    a = true ∧ b = true ∧ c = false ∧ d = false := by decide

-- If 3 and 7 are the two residues, 3 has even exponent on both sides.
theorem center_37 : ∀ a b c d : Bool,
    powBit 3 a * powBit 7 b = 7 →
    powBit 3 c * powBit 7 d = 1 →
    a = false ∧ c = false := by decide

theorem impossible_31 : ∀ a b : Bool, powBit 3 a * powBit 1 b ≠ 7 := by decide
theorem impossible_33 : ∀ a b : Bool, powBit 3 a * powBit 3 b ≠ 7 := by decide

theorem fermat_product : (2 : ℕ)^16-1 = 3*5*17*257 := by decide

#print axioms height_obstruction
#print axioms center_obstruction
#print axioms center_35
#print axioms center_37
#print axioms impossible_31
#print axioms impossible_33
#print axioms fermat_product

end SixSupportM1
