import Coeff38
import Bridge38
namespace Cubic850.N38
open Polynomial
noncomputable section

/-- After an arbitrary nonzero anchor h, the order at 1 transfers to order at h. -/
theorem rescaleDvd {F : ℚ[X]} {h : ℚ} (hh : h ≠ 0) {k : ℕ}
    (hf : (X-1)^k ∣ F) :
    (X-C h)^k ∣ F.comp (C h⁻¹ * X) := by
  obtain ⟨G,hG⟩ := hf
  rw [hG,mul_comp,pow_comp,sub_comp,X_comp,one_comp]
  have E : C h⁻¹*X-1 = C h⁻¹*(X-C h) := by
    rw [mul_sub,←map_mul,inv_mul_cancel₀ hh,map_one]
  rw [E,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- A and B here already include their integral coefficient normalization.
    The two map equalities specify only that normalization, not Padé accuracy. -/
theorem normalizedOrder (A B : ℤ[X]) (n : ℕ) (s : ℚ)
    (hA : A.map (Int.castRingHom ℚ) = C s * (padeA 3 n).comp (C (125:ℚ)⁻¹*X))
    (hB : B.map (Int.castRingHom ℚ) = C s * (padeB 3 n).comp (C (125:ℚ)⁻¹*X)) :
    (X-C (5:ℚ))^(2*n+1) ∣
      (C (5:ℤ)*A.comp (X^3)-X*B.comp (X^3)).map (Int.castRingHom ℚ) := by
  have H := rescaleDvd (h:=5) (by norm_num) (padeOrder (m:=3) (n:=n) (by omega))
  simp only [sub_comp,mul_comp,X_comp,pow_comp] at H
  have E : (C (5:ℚ)⁻¹*X)^3 = C (125:ℚ)⁻¹*X^3 := by
    rw [mul_pow,←map_pow]; norm_num
  simp only [comp_assoc,pow_comp,X_comp,E] at H
  simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,map_comp,Polynomial.map_pow,map_X,
    hA,hB,mul_comp,C_comp,comp_assoc,X_comp]
  change (X-C (5:ℚ))^(2*n+1) ∣ C (5:ℚ)*(C s*(padeA 3 n).comp (C (125:ℚ)⁻¹*X^3))-X*(C s*(padeB 3 n).comp (C (125:ℚ)⁻¹*X^3))
  have hC : C (5:ℚ) * C s * (C (5:ℚ)⁻¹*X) = X*C s := by
    calc
      _ = C ((5:ℚ)*5⁻¹)*C s*X := by rw [map_mul]; ring
      _ = _ := by norm_num
  have E' : C (5:ℚ) * (C s*(padeA 3 n).comp (C (125:ℚ)⁻¹*X^3)) -
      X*(C s*(padeB 3 n).comp (C (125:ℚ)⁻¹*X^3)) =
      (C (5:ℚ)*C s) * ((padeA 3 n).comp (C (125:ℚ)⁻¹*X^3) -
        C (5:ℚ)⁻¹*X*(padeB 3 n).comp (C (125:ℚ)⁻¹*X^3)) := by
    rw [mul_sub,←mul_assoc (C (5:ℚ)*C s),hC]
    ring
  rw [E']
  exact dvd_mul_of_dvd_right H _

theorem normalizedDirect (A B : ℤ[X]) (n : ℕ) (s : ℚ)
    (hA : A.map (Int.castRingHom ℚ) = C s * (padeA 3 n).comp (C (125:ℚ)⁻¹*X))
    (hB : B.map (Int.castRingHom ℚ) = C s * (padeB 3 n).comp (C (125:ℚ)⁻¹*X))
    {x : ℤ} {c : ℕ} (hc : 7≤c) (hk : c≤14*n+7)
    (hx : x^3 ≡ -3 [ZMOD (2:ℤ)^c]) :
    (2:ℤ)^c ∣ 5*A.eval (-3)-x*B.eval (-3) :=
  directBridge A B hc (by omega : c≤7*(2*n+1)) hx (normalizedOrder A B n s hA hB)

theorem normalizedInverse (A B : ℤ[X]) (n : ℕ) (s : ℚ)
    (hA : A.map (Int.castRingHom ℚ) = C s * (padeA 3 n).comp (C (125:ℚ)⁻¹*X))
    (hB : B.map (Int.castRingHom ℚ) = C s * (padeB 3 n).comp (C (125:ℚ)⁻¹*X))
    {y : ℤ} {c : ℕ} (hc : 7≤c) (hk : c≤14*n+7)
    (hy : 3*y^3 ≡ 1 [ZMOD (2:ℤ)^c]) :
    (2:ℤ)^c ∣ y*(5*A.eval (-3))+B.eval (-3) :=
  inverseBridge A B hc (by omega : c≤7*(2*n+1)) hy (normalizedOrder A B n s hA hB)

end
end Cubic850.N38
#print axioms Cubic850.N38.normalizedOrder
#print axioms Cubic850.N38.normalizedDirect
#print axioms Cubic850.N38.normalizedInverse
