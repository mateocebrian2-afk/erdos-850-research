import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.Finite.Basic

namespace Stage85
open Matrix Finset

/-- Distinct nodes suffice for a binomial evaluation minor. Factoring
    the factorials on the Vandermonde side avoids dividing in ZMod p. -/
theorem binom85 {p n : ℕ} (hp : p.Prime) (v : Fin n → ℕ)
    (hinj : Function.Injective (fun i => (v i : ZMod p))) :
    (Matrix.of fun i j : Fin n => (Nat.choose (v j) i : ZMod p)).det ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let A := Matrix.of fun i j : Fin n => (Nat.choose (v j) i : ZMod p)
  have hn := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  rw [det_eval_matrixOfPolynomials_eq_det_vandermonde _
    (fun i => descPochhammer (ZMod p) i)
    (fun i => descPochhammer_natDegree (ZMod p) i)
    (fun i => monic_descPochhammer (ZMod p) i)] at hn
  have he : (Matrix.of fun i j : Fin n =>
        (descPochhammer (ZMod p) j).eval (v i : ZMod p)) =
        Matrix.of (fun i j : Fin n => (Nat.factorial (j : ℕ) : ZMod p) * Aᵀ i j) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, A,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  rw [he, Matrix.det_mul_row, Matrix.det_transpose] at hn
  exact right_ne_zero_of_mul hn

/-- Column units, including powers of denominators, preserve this minor. -/
theorem unitMinor85 {p n : ℕ} (hp : p.Prime) (v : Fin n → ℕ)
    (hinj : Function.Injective (fun i => (v i : ZMod p)))
    (f : Fin n → ZMod p) (hf : ∀ j, f j ≠ 0) :
    (Matrix.of fun i j : Fin n => f j * (Nat.choose (v j) i : ZMod p)).det ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := Matrix.det_mul_row f (Matrix.of fun i j : Fin n => (Nat.choose (v j) i : ZMod p))
  simp only [Matrix.of_apply] at h
  rw [h]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => hf j)) (binom85 hp v hinj)

end Stage85
#print axioms Stage85.binom85
#print axioms Stage85.unitMinor85
