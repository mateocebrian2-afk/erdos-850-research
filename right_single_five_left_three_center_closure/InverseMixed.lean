import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightInverseMixed

-- All exponents in these tables are reduced modulo 4 for units modulo 5.
theorem center_s_residue : ∀ S : Fin 5, ∀ i j : Fin 4,
    i.val%2=0 → j.val%2=1 →
    (3^i.val*S.val^j.val)%5=1 →
    S.val=1 ∨ S.val=4 := by decide

theorem minus_C_qr : ∀ C S : Fin 5, ∀ a b : Fin 4,
    (C.val=1 ∨ C.val=4) → (S.val=1 ∨ S.val=4) →
    (C.val^a.val*S.val^b.val)%5≠3 := by decide

theorem minus_C_even : ∀ C S : Fin 5, ∀ a b : Fin 4,
    C.val≠0 → (S.val=1 ∨ S.val=4) → a.val%2=0 →
    (C.val^a.val*S.val^b.val)%5≠3 := by decide

theorem minus_C3_parity : ∀ a b : Fin 2,
    (3^a.val*7^b.val)%8=7 →
    a.val=0 ∧ b.val=1 := by decide

theorem minus_C7_f_even : ∀ a f b : Fin 2,
    (7^a.val*5^f.val*7^b.val)%8=7 →
    f.val=0 := by decide

theorem plus_external_nr : ∀ p : Fin 5, ∀ d l : Fin 4,
    d.val%2=0 → (3^d.val*p.val^l.val)%5=2 →
    (p.val=2 ∨ p.val=3) ∧ l.val%2=1 := by decide

theorem odd_power_nr : ∀ C : Fin 5, ∀ a : Fin 4,
    (C.val=2 ∨ C.val=3) → a.val%2=1 →
    C.val^a.val%5=2 ∨ C.val^a.val%5=3 := by decide

theorem even_power_qr : ∀ C : Fin 5, ∀ a : Fin 4,
    C.val≠0 → a.val%2=0 →
    C.val^a.val%5=1 ∨ C.val^a.val%5=4 := by decide

theorem residue_power_qr : ∀ S : Fin 5, ∀ b : Fin 4,
    (S.val=1 ∨ S.val=4) →
    S.val^b.val%5=1 ∨ S.val^b.val%5=4 := by decide

theorem residual_right_qr : ∀ C S T P : Fin 5,
    (C.val=2 ∨ C.val=3) →
    (S.val=1 ∨ S.val=4) →
    (T.val=1 ∨ T.val=4) →
    (P.val=2 ∨ P.val=3) →
    (C.val*S.val*T.val*P.val)%5=1 ∨
    (C.val*S.val*T.val*P.val)%5=4 := by decide

theorem residual_left_nr : ∀ u : Fin 4,
    u.val%2=1 →
    (5+5-(2^u.val%5))%5=2 ∨ (5+5-(2^u.val%5))%5=3 := by decide

theorem residue_nonresidue_disjoint : ∀ x : Fin 5,
    (x.val=1 ∨ x.val=4) → (x.val=2 ∨ x.val=3) → False := by decide

-- Exact difference transfer after cancelling the unchanged supporting power and
-- the smaller exponent at 5. The arithmetic proof is independent of primality.
theorem cancel_common (K R L M Q : ℤ)
    (hK:K≠0) (h:K*(L-M)=K*R*Q) : L-M=R*Q := by
  have hh : K*(L-M-R*Q)=0 := by linear_combination h
  have hz := (mul_eq_zero.mp hh).resolve_left hK
  linarith

#print axioms center_s_residue
#print axioms minus_C_qr
#print axioms minus_C_even
#print axioms minus_C3_parity
#print axioms minus_C7_f_even
#print axioms plus_external_nr
#print axioms odd_power_nr
#print axioms even_power_qr
#print axioms residue_power_qr
#print axioms residual_right_qr
#print axioms residual_left_nr
#print axioms residue_nonresidue_disjoint
#print axioms cancel_common

end RightInverseMixed
