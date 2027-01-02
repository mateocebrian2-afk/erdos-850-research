import Mathlib.Tactic
namespace JointExternal850

theorem pivot_iff {p b : ℤ} {v H : ℕ} (hv : v≤H) :
    (∃ w : ℤ, p^H ∣ p^v*w-b) ↔ p^v ∣ b := by
  constructor
  · rintro ⟨w,hw⟩
    have h₁ : p^v ∣ p^v*w := ⟨w,rfl⟩
    have h₂ : p^v ∣ p^v*w-b := dvd_trans (pow_dvd_pow _ hv) hw
    convert dvd_sub h₁ h₂ using 1 <;> ring
  · rintro ⟨w,rfl⟩
    exact ⟨w,by simp⟩

theorem value_difference {m a b x y : ℤ}
    (h₁ : m ∣ a*x+b*y) (h₂ : m ∣ a*x+b*y-1) :
    m ∣ (1:ℤ) := by
  convert dvd_sub h₁ h₂ using 1 <;> ring

-- Each projection is attainable alone, but no common integer realizes both.
theorem strict_joint_example :
    (∃ x : ℤ, 2 ∣ x) ∧ (∃ y : ℤ, 2 ∣ y-1) ∧
    ¬ (∃ z : ℤ, 2 ∣ z ∧ 2 ∣ z-1) := by
  refine ⟨⟨0,by norm_num⟩,⟨1,by norm_num⟩,?_⟩
  rintro ⟨z,h₁,h₂⟩
  omega

theorem linear_combination {m a b c d x y r s : ℤ}
    (h₁ : m ∣ a*x+b*y-r) (h₂ : m ∣ c*x+d*y-s) (u v : ℤ) :
    m ∣ (u*a+v*c)*x+(u*b+v*d)*y-(u*r+v*s) := by
  convert dvd_add (dvd_mul_of_dvd_right h₁ u) (dvd_mul_of_dvd_right h₂ v) using 1 <;> ring

theorem prefix_sound {A : Type*} (P Q : A → Prop) (a : A)
    (hp : P a) (hq : Q a) : ∃ b, P b ∧ Q b := ⟨a,hp,hq⟩

#print axioms pivot_iff
#print axioms value_difference
#print axioms strict_joint_example
#print axioms linear_combination
#print axioms prefix_sound
end JointExternal850
