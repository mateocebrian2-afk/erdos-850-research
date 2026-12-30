import SlabBridge32
namespace Cubic850.N32.Slabs
open Finset Set Real Momentos26

/-- The nonnegative upper envelope of affine functions is convex in a
second independent parameter. In particular, the logarithmic budget can
be retained rather than replaced by the worst-case endpoint everywhere. -/
theorem affineEnvelope {ι : Type*} (l : List ι) (f g : ι → ℝ)
    (A₀ A₁ p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q=1) :
    envList l (fun k a => f k*a+g k) (p*A₀+q*A₁) ≤
      p*envList l (fun k a => f k*a+g k) A₀+
      q*envList l (fun k a => f k*a+g k) A₁ := by
  induction l with
  | nil => simp [envList]
  | cons k l ih =>
    simp only [envList,List.foldr_cons]
    apply max_le
    · have h₀ := mul_le_mul_of_nonneg_left (le_max_left (f k*A₀+g k) (envList l (fun k a => f k*a+g k) A₀)) hp
      have h₁ := mul_le_mul_of_nonneg_left (le_max_left (f k*A₁+g k) (envList l (fun k a => f k*a+g k) A₁)) hq
      unfold envList at h₀ h₁
      have he := congrArg (fun z : ℝ => z*g k) h
      linarith only [h₀,h₁,he]
    · have h₀ := mul_le_mul_of_nonneg_left (le_max_right (f k*A₀+g k) (envList l (fun k a => f k*a+g k) A₀)) hp
      have h₁ := mul_le_mul_of_nonneg_left (le_max_right (f k*A₁+g k) (envList l (fun k a => f k*a+g k) A₁)) hq
      unfold envList at ih h₀ h₁
      linarith only [ih,h₀,h₁]

/-- Linear transport, nonnegative weighted envelopes and an affine floor:
the two endpoint inequalities suffice for every intermediate budget.
The weights/mesh and dual coefficients must be held fixed. -/
theorem budgetEndpoints {ι κ : Type*} [Fintype κ] (l : List ι)
    (f g : κ → ι → ℝ) (w : κ → ℝ) (hw : ∀ j,0 ≤ w j)
    (C D E H A₀ A₁ p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q=1)
    (h₀ : C*A₀+D+∑ j,w j*envList l (fun k a => f j k*a+g j k) A₀ ≤ E*A₀+H)
    (h₁ : C*A₁+D+∑ j,w j*envList l (fun k a => f j k*a+g j k) A₁ ≤ E*A₁+H) :
    C*(p*A₀+q*A₁)+D+∑ j,w j*envList l (fun k a => f j k*a+g j k) (p*A₀+q*A₁)
       ≤ E*(p*A₀+q*A₁)+H := by
  have hh := sum_le_sum (s:=(univ : Finset κ)) (fun j _ =>
    mul_le_mul_of_nonneg_left (affineEnvelope l (f j) (g j) A₀ A₁ p q hp hq h) (hw j))
  simp_rw [mul_add,show ∀ x y z : ℝ,x*(y*z)=y*(x*z) from fun _ _ _ => by ring,
    sum_add_distrib,←mul_sum] at hh
  have H₀ := mul_le_mul_of_nonneg_left h₀ hp
  have H₁ := mul_le_mul_of_nonneg_left h₁ hq
  have he := congrArg (fun z : ℝ => z*D) h
  have he' := congrArg (fun z : ℝ => z*H) h
  linarith only [hh,H₀,H₁,he,he']

end Cubic850.N32.Slabs
#print axioms Cubic850.N32.Slabs.budgetEndpoints
