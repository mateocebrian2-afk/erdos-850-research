import Coeff38
import Bridge38
import Mathlib.NumberTheory.Multiplicity
namespace Cubic850.N38
open Polynomial
noncomputable section

/-- All odd powers are injective on the odd residue classes modulo 2^v.
    This is the prime-2, odd exponent case of lifting the exponent. -/
theorem oddPowerCancel {m v : ℕ} {a x : ℤ} (hm : Odd m)
    (ha : Odd a) (hx : Odd x) (h : (2:ℤ)^v ∣ x^m-a^m) :
    (2:ℤ)^v ∣ x-a := by
  have hd : (2:ℤ) ∣ x-a := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := ha
    refine ⟨i-j,?_⟩
    rw [hi,hj]
    ring
  have hnx : ¬ (2:ℤ) ∣ x := by
    obtain ⟨i,hi⟩ := hx
    omega
  have hnm : ¬ (2:ℤ) ∣ (m:ℤ) := by
    obtain ⟨i,hi⟩ := hm
    omega
  have hp : Prime (2:ℤ) := by norm_num
  rw [pow_dvd_iff_le_emultiplicity,
    emultiplicity_pow_sub_pow_of_prime hp hd hnx hnm] at h
  exact pow_dvd_iff_le_emultiplicity.mpr h

/-- Given any odd anchor a to an odd m-th root modulo 2^v, a Padé
    polynomial with root order k at a transfers to accuracy min(c,v*k). -/
theorem anchorBridge (A B : ℤ[X]) {m v c k : ℕ} {a x D : ℤ}
    (hm : Odd m) (ha : Odd a) (hx : Odd x)
    (hvc : v≤c) (hck : c≤v*k)
    (hanchor : a^m ≡ D [ZMOD (2:ℤ)^v])
    (hroot : x^m ≡ D [ZMOD (2:ℤ)^c])
    (hf : (X-C (a:ℚ))^k ∣
      (C a*A.comp (X^m)-X*B.comp (X^m)).map (Int.castRingHom ℚ)) :
    (2:ℤ)^c ∣ a*A.eval D-x*B.eval D := by
  have hre := hroot.of_dvd (pow_dvd_pow _ hvc)
  have he : a^m ≡ x^m [ZMOD (2:ℤ)^v] := hanchor.trans hre.symm
  have hd := oddPowerCancel hm ha hx (Int.modEq_iff_dvd.mp he)
  have hF : (X-C a)^k ∣ C a*A.comp (X^m)-X*B.comp (X^m) := by
    apply (Polynomial.map_dvd_map (Int.castRingHom ℚ) (Int.cast_injective)
      ((monic_X_sub_C a).pow k)).mp
    simpa using hf
  obtain ⟨G,hG⟩ := hF
  have E := congrArg (Polynomial.eval x) hG
  simp only [eval_sub,eval_mul,eval_C,eval_X,eval_comp,eval_pow] at E
  have hdiv : (2:ℤ)^(v*k) ∣ (x-a)^k := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hd k
  have hdiv' : (2:ℤ)^c ∣ a*A.eval (x^m)-x*B.eval (x^m) := by
    rw [E]
    exact dvd_trans (pow_dvd_pow _ hck) (dvd_mul_of_dvd_left hdiv _)
  have L := ((Int.ModEq.refl a).mul (evalModEq A hroot)).sub
    ((Int.ModEq.refl x).mul (evalModEq B hroot))
  exact Int.modEq_zero_iff_dvd.mp (L.symm.trans (Int.modEq_zero_iff_dvd.mpr hdiv'))

end
end Cubic850.N38
#print axioms Cubic850.N38.oddPowerCancel
#print axioms Cubic850.N38.anchorBridge
