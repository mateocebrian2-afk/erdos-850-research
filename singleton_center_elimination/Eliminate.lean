import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace SingletonCenterElimination

theorem two_cycle (v : ℕ) :
    (2 : Fin 7)^v = 1 ∨ (2 : Fin 7)^v = 2 ∨ (2 : Fin 7)^v = 4 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ]
    rcases ih with h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide

theorem base_residues (r p : Fin 7)
    (hp : p = 1 ∨ p = 2 ∨ p = 4)
    (hr : r+1 = 3*p) : r = 2 ∨ r = 5 ∨ r = 4 := by
  revert r p
  decide

theorem sixth_power (r : Fin 7)
    (hr : r = 2 ∨ r = 5 ∨ r = 4) : r^6 = 1 := by
  revert r
  decide

theorem cube_table : ∀ r z : Fin 7,
    (r = 2 ∨ r = 5 ∨ r = 4) →
    r^5+1 ≠ (r+1)*z^3 := by decide

-- Covers arbitrary v and arbitrary exponent 6k+5.
theorem cube_obstruction_mod7 (v k : ℕ) (r z : Fin 7)
    (hr : r+1 = 3*(2 : Fin 7)^v)
    (heq : r^(6*k+5)+1 = (r+1)*z^3) : False := by
  have hb := base_residues r ((2 : Fin 7)^v) (two_cycle v) hr
  have h6 := sixth_power r hb
  rw [pow_add, pow_mul, h6, one_pow, one_mul] at heq
  exact cube_table r z hb heq

theorem mixed_orientation : ∀ U R L H : Fin 3,
    U=1 → R=2 → H=U+R → L+R=U → H=0 ∧ L=2 := by decide

theorem mixed_d1_resultant (r R C s t : ℤ)
    (ht : 3*t=C*s+2*R)
    (hx : s*t=2*(r+1)*C-1) :
    C*(6*(r+1)-s*s)=2*R*s+3 := by
  nlinarith [congrArg (fun x : ℤ => s*x) ht]

theorem singleton_t_d1_resultant (r R C s t : ℤ)
    (ht : t=3*C*s-2*R)
    (hx : s*t=2*(r+1)*C-1) :
    C*(3*s*s-2*(r+1))=2*R*s-1 := by
  nlinarith [congrArg (fun x : ℤ => s*x) ht]

theorem small_positive_resultant (C Z k : ℤ)
    (hC : 0 < C) (hZ : 0 < Z) (hsmall : Z < C)
    (heq : C*k=Z) : False := by
  by_cases hk : k ≤ 0
  · have hm := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hC) hk
    omega
  · have hm : 0 ≤ C*(k-1) := mul_nonneg (le_of_lt hC) (by omega)
    nlinarith

theorem finite_base_inequality : (63 : ℕ) < 6*11 := by decide

theorem mixed_C_lower (C : ℕ)
    (h14 : C % 14 = 1) (h8 : C % 8 = 3) : 43 ≤ C := by
  by_contra hc
  have hbound : C < 43 := by omega
  interval_cases C <;> norm_num at *

theorem last_mixed_power_bound : (11 : ℕ)^6 < 43^5 := by decide

#print axioms two_cycle
#print axioms base_residues
#print axioms sixth_power
#print axioms cube_table
#print axioms cube_obstruction_mod7
#print axioms mixed_orientation
#print axioms mixed_d1_resultant
#print axioms singleton_t_d1_resultant
#print axioms small_positive_resultant
#print axioms finite_base_inequality
#print axioms mixed_C_lower
#print axioms last_mixed_power_bound

end SingletonCenterElimination
