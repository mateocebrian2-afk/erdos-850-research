import Scale38
import Odd38
namespace Cubic850.N38
open Polynomial
noncomputable section

/-- Uniform normalized integer-polynomial Padé accuracy for arbitrary m and
    arbitrary nonzero integer anchor a. -/
theorem normalizedAnchorOrder (A B : ℤ[X]) {m n : ℕ} (hm : 2≤m)
    (a : ℤ) (ha : a≠0) (s : ℚ)
    (hA : A.map (Int.castRingHom ℚ) = C s * (padeA m n).comp (C ((a:ℚ)^m)⁻¹*X))
    (hB : B.map (Int.castRingHom ℚ) = C s * (padeB m n).comp (C ((a:ℚ)^m)⁻¹*X)) :
    (X-C (a:ℚ))^(2*n+1) ∣
      (C a*A.comp (X^m)-X*B.comp (X^m)).map (Int.castRingHom ℚ) := by
  have ha' : (a:ℚ)≠0 := by exact_mod_cast ha
  have H := rescaleDvd (h:=(a:ℚ)) ha' (padeOrder (m:=m) (n:=n) hm)
  have E : (C (a:ℚ)⁻¹*X)^m = C ((a:ℚ)^m)⁻¹*X^m := by
    rw [mul_pow,←map_pow,inv_pow]
  simp only [sub_comp,mul_comp,X_comp,comp_assoc,pow_comp,E] at H
  simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,map_comp,Polynomial.map_pow,map_X,
    hA,hB,mul_comp,C_comp,comp_assoc,X_comp]
  change (X-C (a:ℚ))^(2*n+1) ∣
    C (a:ℚ)*(C s*(padeA m n).comp (C ((a:ℚ)^m)⁻¹*X^m)) -
    X*(C s*(padeB m n).comp (C ((a:ℚ)^m)⁻¹*X^m))
  have hC : C (a:ℚ) * C s * (C (a:ℚ)⁻¹*X) = X*C s := by
    calc
      _ = C ((a:ℚ)*(a:ℚ)⁻¹)*C s*X := by rw [map_mul]; ring
      _ = _ := by rw [mul_inv_cancel₀ ha',map_one,one_mul,mul_comm]
  have E' : C (a:ℚ) * (C s*(padeA m n).comp (C ((a:ℚ)^m)⁻¹*X^m)) -
      X*(C s*(padeB m n).comp (C ((a:ℚ)^m)⁻¹*X^m)) =
      (C (a:ℚ)*C s) * ((padeA m n).comp (C ((a:ℚ)^m)⁻¹*X^m) -
        C (a:ℚ)⁻¹*X*(padeB m n).comp (C ((a:ℚ)^m)⁻¹*X^m)) := by
    rw [mul_sub,←mul_assoc (C (a:ℚ)*C s),hC]
    ring
  rw [E']
  exact dvd_mul_of_dvd_right H _

/-- This theorem covers the quintic and septic branches as well as the cubic
    one. Coefficient integrality/normalization is an explicit hypothesis;
    no approximation or divisibility certificate is assumed. -/
theorem normalizedAnchor (A B : ℤ[X]) {m n v c : ℕ}
    (hm : 2≤m) (hmo : Odd m) {a x D : ℤ} (ha : Odd a) (hx : Odd x) (s : ℚ)
    (hA : A.map (Int.castRingHom ℚ) = C s * (padeA m n).comp (C ((a:ℚ)^m)⁻¹*X))
    (hB : B.map (Int.castRingHom ℚ) = C s * (padeB m n).comp (C ((a:ℚ)^m)⁻¹*X))
    (hvc : v≤c) (hck : c≤v*(2*n+1))
    (hanchor : a^m ≡ D [ZMOD (2:ℤ)^v])
    (hroot : x^m ≡ D [ZMOD (2:ℤ)^c]) :
    (2:ℤ)^c ∣ a*A.eval D-x*B.eval D := by
  have ha' : a≠0 := by obtain ⟨i,hi⟩ := ha; omega
  exact anchorBridge A B hmo ha hx hvc hck hanchor hroot
    (normalizedAnchorOrder A B hm a ha' s hA hB)

end
end Cubic850.N38
#print axioms Cubic850.N38.normalizedAnchorOrder
#print axioms Cubic850.N38.normalizedAnchor
