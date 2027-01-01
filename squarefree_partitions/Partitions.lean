import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace SquarefreePartitions

-- Each row gives the product residues in a fixed order.
theorem residue_rows :
    ((3 : Fin 8) * 7 * 1 = 5) ∧
    ((3 : Fin 8) * 3 * 1 = 1) ∧
    ((3 : Fin 8) * 3 * 7 = 7) ∧
    ((3 : Fin 8) * 3 = 1) ∧
    ((7 : Fin 8) * 1 = 7) ∧
    ((3 : Fin 8) * 7 = 5) ∧
    ((3 : Fin 8) * 1 = 3) := by decide

theorem singleton_resultant (r R C D : ℤ)
    (hD : D = C-2*R)
    (hd : D ∣ 3*(2*(r+1)*C-1)) :
    D ∣ 12*(r+1)*R-3 := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨k-6*(r+1), ?_⟩
  calc
    12*(r+1)*R-3 = 3*(2*(r+1)*C-1)-6*(r+1)*D := by rw [hD]; ring
    _ = D*(k-6*(r+1)) := by rw [hk]; ring

theorem same_position_resultant (r R C D : ℤ)
    (heq : r*R^2+1 = (r+1)*C^2)
    (hd : D ∣ 3*C-2*R)
    (hc : D ∣ 2*r*R^2+1) :
    D ∣ 13*r+4 := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨l,hl⟩ := hc
  refine ⟨2*r*(r+1)*k*(3*C+2*R)-(5*r-4)*l, ?_⟩
  calc
    13*r+4 =
        2*r*(9*(r*R^2+1)-4*(r+1)*R^2)-(5*r-4)*(2*r*R^2+1) := by ring
    _ = 2*r*(r+1)*(3*C-2*R)*(3*C+2*R)-(5*r-4)*(2*r*R^2+1) := by
      rw [heq]
      ring
    _ = D*(2*r*(r+1)*k*(3*C+2*R)-(5*r-4)*l) := by rw [hk,hl]; ring

theorem singleton_height (r R L : ℤ)
    (hr : 11 ≤ r) (hR : 0 < R)
    (hL : (r-1)*r^2*R-2*R < L) :
    12*(r+1)*R-3 < L := by
  have hr0 : 0 ≤ r := by omega
  have h1 : 0 ≤ (r-11)*r := mul_nonneg (by omega) hr0
  have h2 : 0 ≤ (r-1)*r^2 - 10*r^2 := by
    have := mul_nonneg (show 0 ≤ r-11 by omega) (sq_nonneg r)
    nlinarith
  have h3 : 0 ≤ (r-1)*r^2 - (12*(r+1)+2) := by nlinarith
  have h4 : 0 ≤ ((r-1)*r^2-(12*(r+1)+2))*R := mul_nonneg h3 (le_of_lt hR)
  nlinarith

theorem center_resultant_height (r D : ℤ)
    (hr : 11 ≤ r) (hD : (r-3)*r^3 ≤ D) :
    13*r+4 < D := by
  have hr0 : 0 ≤ r := by omega
  have h1 : 0 ≤ (r-11)*r := mul_nonneg (by omega) hr0
  have h2 : 0 ≤ (r-1)*r^2 := mul_nonneg (by omega) (sq_nonneg r)
  have h3 : 0 ≤ (r-11)*r^3 := mul_nonneg (by omega) (pow_nonneg hr0 3)
  nlinarith


-- The specialized no-square premise is the signed Ljunggren theorem.
-- The premise is external; this lemma does not formalize Ljunggren's proof.
theorem odd_exponent_of_no_square (r C a d : ℕ)
    (hNoSquare : ∀ z : ℕ, (r+1)*(z*z) ≠ r^a+1)
    (hQ : (r+1)*C^d = r^a+1) : ¬ Even d := by
  intro hd
  obtain ⟨k,hk⟩ := hd
  apply hNoSquare (C^k)
  simpa [hk, pow_add] using hQ

#print axioms odd_exponent_of_no_square
#print axioms residue_rows
#print axioms singleton_resultant
#print axioms same_position_resultant
#print axioms singleton_height
#print axioms center_resultant_height

end SquarefreePartitions
