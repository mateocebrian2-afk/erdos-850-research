import Mathlib.Tactic

namespace Stage75

/-- At exact equality of the signed factors, the residual would have
    2-adic valuation c + 2 v, whereas the Padé certificate forces at least a k. -/
theorem noCollision75 (a c d k v p : ℕ) (A B Z Y x eps : ℤ)
    (hodd : Odd p) (hgap : c+2*v<a*k) (hx : (2:ℤ)^a ∣ x)
    (hB : ∃ w : ℤ, Odd w ∧ B=2^v*w)
    (hE : Z^2*Y = 1+2^c*(p:ℤ)^d) (hP : x^k ∣ Y*A^2-B^2)
    (he : eps=1 ∨ eps= -1) (h : B*Z-eps*A=0) : False := by
  obtain ⟨w, hw, hBw⟩ := hB
  have he2 : eps^2=1 := by rcases he with rfl|rfl <;> norm_num
  have hA : A^2=(B*Z)^2 := by
    rw [sub_eq_zero.mp h,mul_pow,he2,one_mul]
  have hR : Y*A^2-B^2=2^(c+2*v)*((p:ℤ)^d*w^2) := by
    calc
      Y*A^2-B^2 = (Z^2*Y - 1)*B^2 := by rw [hA]; ring
      _ = (2^c*(p:ℤ)^d)*(2^v*w)^2 := by rw [hE,add_sub_cancel_left,hBw]
      _ = _ := by rw [pow_add, Nat.mul_comm 2 v, pow_mul]; ring
  have hxk : (2:ℤ)^(a*k) ∣ x^k := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hx k
  have hdiv := (pow_dvd_pow (2:ℤ) (show c+2*v+1≤a*k from hgap)).trans (hxk.trans hP)
  rw [hR,pow_succ] at hdiv
  obtain ⟨z,hz⟩ := hdiv
  rw [mul_assoc] at hz
  have hz' := mul_left_cancel₀ (by positivity : (2:ℤ)^(c+2*v)≠0) hz
  have hp : Odd (p:ℤ) := by exact_mod_cast hodd
  have H : Odd ((p:ℤ)^d*w^2) := hp.pow.mul hw.pow
  obtain ⟨r, hr⟩ := H
  omega

end Stage75
#print axioms Stage75.noCollision75
