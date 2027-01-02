import Mathlib.Tactic
namespace MixedPrimary850

-- Constructively combine the two projections by a Bezout identity.
theorem crt_from_bezout (m n u v a b : ℤ)
    (h : u*m+v*n=1) :
    ∃ x : ℤ, m ∣ x-a ∧ n ∣ x-b := by
  refine ⟨a*v*n+b*u*m, ⟨u*(b-a), ?_⟩, ⟨v*(a-b), ?_⟩⟩
  · linear_combination a*h
  · linear_combination b*h

-- No choice of a common residue at each prime can realize this
-- two-primary example, although either primary projection allows a match.
theorem mixed_obstruction (a b : ℤ)
    (hA : (a % 2 = 0 ∧ b % 3 = 0) ∨ (a % 2 = 1 ∧ b % 3 = 1))
    (hB : (a % 2 = 0 ∧ b % 3 = 1) ∨ (a % 2 = 1 ∧ b % 3 = 0)) :
    False := by
  rcases hA with hA|hA <;> rcases hB with hB|hB <;> omega

theorem each_primary_compatible :
    (∃ x : ℤ, x % 2 = 0 ∧ x % 2 = 0) ∧
    (∃ y : ℤ, y % 3 = 0 ∧ y % 3 = 0) := by
  exact ⟨⟨0,by norm_num,by norm_num⟩,⟨0,by norm_num,by norm_num⟩⟩

theorem local_crt_options :
    (∃ x : ℤ, x % 2 = 0 ∧ x % 3 = 0) ∧
    (∃ x : ℤ, x % 2 = 1 ∧ x % 3 = 1) ∧
    (∃ x : ℤ, x % 2 = 0 ∧ x % 3 = 1) ∧
    (∃ x : ℤ, x % 2 = 1 ∧ x % 3 = 0) := by
  exact ⟨⟨0,by norm_num,by norm_num⟩,⟨1,by norm_num,by norm_num⟩,
         ⟨4,by norm_num,by norm_num⟩,⟨3,by norm_num,by norm_num⟩⟩

-- A true joint solution always survives an arc-pruning step.
theorem arc_sound {A B : Type*} (P : A → Prop) (Q : B → Prop)
    (C : A → B → Prop) (a : A) (b : B)
    (ha : P a) (hb : Q b) (hc : C a b) :
    P a ∧ (∃ y, Q y ∧ C a y) := ⟨ha,b,hb,hc⟩

-- The converse is not true in general: three pairwise satisfiable
-- odd-cycle constraints do not have a global assignment.
theorem triangle_obstruction (a b c : Bool)
    (h₁ : a ≠ b) (h₂ : b ≠ c) (h₃ : c ≠ a) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

#print axioms crt_from_bezout
#print axioms mixed_obstruction
#print axioms each_primary_compatible
#print axioms local_crt_options
#print axioms arc_sound
#print axioms triangle_obstruction
end MixedPrimary850
