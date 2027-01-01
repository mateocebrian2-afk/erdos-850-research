import Mathlib.Tactic
namespace Stage75

/-- At most one signed factor can have nontrivial p-adic valuation.
The polynomial congruence and the shifted equation supply the full
divisor before the choice of sign. -/
theorem sign75 (p n d c : ℕ) (X Y A B Z : ℤ)
    (hp : p.Prime) (hp2 : 2<p) (hn : n≤d)
    (hB : ¬(p:ℤ) ∣ B) (hZ : ¬(p:ℤ) ∣ Z)
    (hX : (p:ℤ)^n ∣ X) (hP : X ∣ Y*A^2-B^2)
    (hE : Z^2*Y = 1+2^c*(p:ℤ)^d) :
    ∃ eps : ℤ, (eps=1 ∨ eps= -1) ∧ (p:ℤ)^n ∣ B*Z-eps*A := by
  have hpI := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hp2)
  have hprod : (p:ℤ)^n ∣ (B*Z-A)*(B*Z+A) := by
    have H := dvd_mul_of_dvd_right (pow_dvd_pow (p:ℤ) hn) ((2:ℤ)^c)
    have E : (B*Z-A)*(B*Z+A) = 2^c*(p:ℤ)^d*A^2 - Z^2*(Y*A^2-B^2) := by
      linear_combination A^2*hE
    rw [E]
    exact dvd_sub (dvd_mul_of_dvd_left H _) (dvd_mul_of_dvd_right (hX.trans hP) _)
  by_cases hm : (p:ℤ) ∣ B*Z-A
  · have hplus : ¬ (p:ℤ) ∣ B*Z+A := by
      intro hh
      have hh' := dvd_add hm hh
      rw [show B*Z-A+(B*Z+A)=2*(B*Z) by ring] at hh'
      exact hpI.not_dvd_mul h2 (hpI.not_dvd_mul hB hZ) hh'
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [one_mul]
    exact hpI.pow_dvd_of_dvd_mul_right n hplus hprod
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [neg_one_mul, sub_neg_eq_add]
    exact hpI.pow_dvd_of_dvd_mul_left n hm hprod

end Stage75
#print axioms Stage75.sign75
