import Mathlib.Tactic
namespace ThueCover850

theorem cube_pair_reduction (A B u v M i : ℤ)
    (h1 : M+i=A*u^3) (h2 : M+i+1=B*v^3) :
    B*v^3-A*u^3=1 := by linarith

theorem monic_transform (A B u v : ℤ)
    (h : B*v^3-A*u^3=1) :
    (B*v)^3-(A*B^2)*u^3=B^2 := by
  calc
    (B*v)^3-(A*B^2)*u^3 = B^2*(B*v^3-A*u^3) := by ring
    _ = B^2 := by rw [h, mul_one]

theorem recover_center (A u M i : ℤ) (h : M+i=A*u^3) :
    M=A*u^3-i := by linarith

theorem known_thue_solution_forces_center
    {A B u v u0 v0 M i : ℤ}
    (huniq : ∀ a b c d : ℤ, 0<a → 0<b → 0<c → 0<d →
      |B*b^3-A*a^3|=1 → |B*d^3-A*c^3|=1 → a=c ∧ b=d)
    (hu : 0<u) (hv : 0<v) (hu0 : 0<u0) (hv0 : 0<v0)
    (h : B*v^3-A*u^3=1) (h0 : |B*v0^3-A*u0^3|=1)
    (hm : M+i=A*u^3) :
    M=A*u0^3-i := by
  have hh : |B*v^3-A*u^3|=1 := by rw [h]; norm_num
  obtain ⟨eq,_⟩:=huniq u v u0 v0 hu hv hu0 hv0 hh h0
  rw [eq] at hm
  linarith

-- A cover of the surviving mask edges suffices. The two premises
-- 'leftDone'/'rightDone' are separately certified equation results.
theorem pair_cover_sound {α β : Type*} (E : α → β → Prop)
    (L : α → Prop) (R : β → Prop)
    (hcover : ∀ a b, E a b → L a ∨ R b)
    (a : α) (b : β) (he : E a b) : L a ∨ R b :=
  hcover a b he

theorem closed_cover_forces_equal {α β : Type*} (E : α → β → Prop)
    (L : α → Prop) (R : β → Prop) (N M : ℤ)
    (hcover : ∀ a b, E a b → L a ∨ R b)
    (hL : ∀ a b, E a b → L a → M=N)
    (hR : ∀ a b, E a b → R b → M=N)
    (a : α) (b : β) (he : E a b) : M=N := by
  rcases hcover a b he with hl | hr
  · exact hL a b he hl
  · exact hR a b he hr

#print axioms cube_pair_reduction
#print axioms monic_transform
#print axioms recover_center
#print axioms known_thue_solution_forces_center
#print axioms pair_cover_sound
#print axioms closed_cover_forces_equal
end ThueCover850
