import Mathlib.Tactic
import Mathlib.GroupTheory.OrderOfElement

namespace ExternalFiveGlobalJacobi

-- Square-root factor T: use only its residues, not a bound on a,v.
theorem split_residues (T : ℕ) (h8 : T%8=0) (hT : 1≤T) :
    (T-1)%8=7 ∧ (T+1)%8=1 := by omega

theorem minus_normalized_bit : ∀ (beta u chi3 : Fin 2),
    (beta.val*(u.val+chi3.val))%2=1 →
    beta.val=1 ∧ (u.val+chi3.val)%2=1 := by decide

-- C=7 case. z is the character bit of C mod 3; B/3^beta
-- has character z^beta. The unequal valuations identify that bit.
theorem plus_unequal_bits : ∀ (beta z bchar : Fin 2),
    bchar.val=(z.val*beta.val)%2 →
    ((beta.val=0 ∧ bchar.val=z.val) ∨ (beta.val=1 ∧ bchar.val=0)) →
    z.val=0 := by decide

theorem equal_valuation_residue : ∀ (C U : Fin 3),
    (C.val=1 ∧ U.val=2) ∨ (C.val=2 ∧ U.val=1) →
    C.val ≠ U.val := by decide

theorem equal_valuation_quotient : ∀ (C U a : Fin 3),
    ((C.val=1 ∧ U.val=2) ∨ (C.val=2 ∧ U.val=1)) →
    ((C.val+3-U.val*a.val%3)%3=0 ↔ a.val=2) := by decide

theorem C7_r2_a3 (v a : ℕ) (hv : v%2=0) (h4 : v%4≠0)
    (ha : 1≤a) (h5 : (v+a-1)%4=0) :
    v%4=2 ∧ a%4=3 := by omega

theorem C5_r2_a1 (v a : ℕ) (hv : v%4=0) (ha : 1≤a)
    (h5 : (v+a-1)%4=0) : a%4=1 := by omega

theorem r4_a_mod3 (a : ℕ) (h1 : 1≤a) (h2 : a%3≠0)
    (h3 : (a-1)%3≠0) : a%3=2 := by omega

theorem r4_class : ∀ C : Fin 120,
    C.val%8=5 → C.val%3=2 → (C.val%5=1 ∨ C.val%5=4) →
    C.val=29 ∨ C.val=101 := by
  intro C h8 h3 h5
  have hx := C.isLt
  omega

theorem r2_C5_class : ∀ C : Fin 120,
    C.val%8=5 → C.val%3=1 → (C.val%5=2 ∨ C.val%5=3) →
    C.val=13 ∨ C.val=37 := by
  intro C h8 h3 h5
  have hx := C.isLt
  omega

theorem r2_C7_class : ∀ C : Fin 120,
    C.val%8=7 → C.val%3=1 → (C.val%5=1 ∨ C.val%5=4) →
    C.val=31 ∨ C.val=79 := by
  intro C h8 h3 h5
  have hx := C.isLt
  omega

-- If 3 divides G, compare Y-1 and Y^3-1. The quotient has
-- precisely one factor of 3, since Y=1+3k.
theorem cubic_lift (k : ℤ) :
    (1+3*k)^3-1 = (3*k)*3*(1+3*k+3*k^2) := by ring

theorem cubic_lift_unit (k : ℤ) :
    (1+3*k+3*k^2)%3=1 := by
  omega

theorem parity_shift (b : ℕ) (hb : b%2=1) : (b+1)%2=0 := by omega

-- A common center order g=3^j dividing E is one when a=2 mod3
-- and v=0 mod3 (E=abs(v+1-a) is not divisible by 3).
theorem E_not_three (v a : ℤ) (hv : v%3=0) (ha : a%3=2) :
    (v+1-a)%3≠0 := by omega

theorem common_order_one (j E : ℕ) (h : 3^j ∣ E) (hn : ¬ 3 ∣ E) :
    j=0 := by
  cases j with
  | zero => rfl
  | succ j =>
    exfalso
    apply hn
    apply dvd_trans _ h
    exact ⟨3^j, by rw [pow_succ]; ring⟩

#print axioms split_residues
#print axioms minus_normalized_bit
#print axioms plus_unequal_bits
#print axioms equal_valuation_residue
#print axioms equal_valuation_quotient
#print axioms C7_r2_a3
#print axioms C5_r2_a1
#print axioms r4_a_mod3
#print axioms r4_class
#print axioms r2_C5_class
#print axioms r2_C7_class
#print axioms cubic_lift
#print axioms cubic_lift_unit
#print axioms parity_shift
#print axioms E_not_three
#print axioms common_order_one
end ExternalFiveGlobalJacobi
