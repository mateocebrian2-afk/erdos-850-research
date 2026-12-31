import Nodes38
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
namespace Cubic850.N38
open Polynomial
noncomputable section

theorem cube128 {x : ℤ} {c : ℕ} (hc : 7 ≤ c)
    (hx : x^3 ≡ -3 [ZMOD (2:ℤ)^c]) : (128:ℤ) ∣ x-5 := by
  have hd : (128:ℤ) ∣ (2:ℤ)^c := by
    change (2:ℤ)^7 ∣ (2:ℤ)^c
    exact pow_dvd_pow _ hc
  have H := hx.of_dvd hd
  have H' : (x : ZMod 128)^3 = -3 := by
    have H'' := (ZMod.intCast_eq_intCast_iff (x^3) (-3) 128).mpr H
    simpa using H''
  have check : ∀ a : ZMod 128, a^3 = -3 → a=5 := by native_decide
  have E : (x : ZMod 128) = (5:ℤ) := by simpa using check _ H'
  have M := (ZMod.intCast_eq_intCast_iff 5 x 128).mp E.symm
  exact Int.modEq_iff_dvd.mp M

theorem evalModEq (F : ℤ[X]) {x y M : ℤ} (h : x ≡ y [ZMOD M]) :
    F.eval x ≡ F.eval y [ZMOD M] := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a => simpa only [eval_monomial] using (Int.ModEq.refl a).mul (h.pow n)

theorem descendMonic {F : ℤ[X]} {k : ℕ}
    (h : (X-C (5:ℚ))^k ∣ F.map (Int.castRingHom ℚ)) :
    (X-C (5:ℤ))^k ∣ F := by
  apply (Polynomial.map_dvd_map (Int.castRingHom ℚ) (Int.cast_injective)
    ((monic_X_sub_C 5).pow k)).mp
  simpa using h

/-- Only polynomial divisibility is needed: no p-adic convergence assumptions. -/
theorem directBridge (A B : ℤ[X]) {x : ℤ} {c k : ℕ}
    (hc : 7 ≤ c) (hk : c ≤ 7*k)
    (hx : x^3 ≡ -3 [ZMOD (2:ℤ)^c])
    (hf : (X-C (5:ℚ))^k ∣
      (C (5:ℤ)*A.comp (X^3)-X*B.comp (X^3)).map (Int.castRingHom ℚ)) :
    (2:ℤ)^c ∣ 5*A.eval (-3)-x*B.eval (-3) := by
  obtain ⟨G,hG⟩ := descendMonic hf
  have E := congrArg (Polynomial.eval x) hG
  simp only [eval_sub,eval_mul,eval_C,eval_X,eval_comp,eval_pow] at E
  have hdiv : (2:ℤ)^(7*k) ∣ (x-5)^k := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (cube128 hc hx) k
  have D : (2:ℤ)^c ∣ 5*A.eval (x^3)-x*B.eval (x^3) := by
    rw [E]
    exact dvd_trans (pow_dvd_pow _ hk) (dvd_mul_of_dvd_left hdiv _)
  have L := ((Int.ModEq.refl (5:ℤ)).mul (evalModEq A hx)).sub
    ((Int.ModEq.refl x).mul (evalModEq B hx))
  exact Int.modEq_zero_iff_dvd.mp (L.symm.trans (Int.modEq_zero_iff_dvd.mpr D))

theorem inverseBridge (A B : ℤ[X]) {y : ℤ} {c k : ℕ}
    (hc : 7 ≤ c) (hk : c ≤ 7*k)
    (hy : 3*y^3 ≡ 1 [ZMOD (2:ℤ)^c])
    (hf : (X-C (5:ℚ))^k ∣
      (C (5:ℤ)*A.comp (X^3)-X*B.comp (X^3)).map (Int.castRingHom ℚ)) :
    (2:ℤ)^c ∣ y*(5*A.eval (-3))+B.eval (-3) := by
  let x : ℤ := -3*y^2
  have hx : x^3 ≡ -3 [ZMOD (2:ℤ)^c] := by
    have H := (Int.ModEq.refl (-3:ℤ)).mul (hy.pow 2)
    convert H using 1 <;> dsimp [x] <;> ring
  have hxy : y*x ≡ -1 [ZMOD (2:ℤ)^c] := by
    convert hy.neg using 1 <;> dsimp [x] <;> ring
  have D := directBridge A B hc hk hx hf
  have E := (Int.ModEq.refl y).mul (Int.modEq_zero_iff_dvd.mpr D)
  have L := (Int.ModEq.refl (y*(5*A.eval (-3)))).sub
    (hxy.mul (Int.ModEq.refl (B.eval (-3))))
  have L' : y*(5*A.eval (-3)-x*B.eval (-3)) ≡
      y*(5*A.eval (-3))+B.eval (-3) [ZMOD (2:ℤ)^c] := by
    convert L using 1 <;> ring
  exact Int.modEq_zero_iff_dvd.mp (L'.symm.trans (by simpa using E))

end
end Cubic850.N38
#print axioms Cubic850.N38.directBridge
#print axioms Cubic850.N38.inverseBridge
