import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Tactic
namespace Stage86
open MvPolynomial Finset
set_option maxHeartbeats 1000000
variable {F : Type} [Field F]

noncomputable def shift86 (z : Fin 2 → F) :=
  bind₁ (fun i => (X i + C (z i) : MvPolynomial (Fin 2) F))

theorem evalShift86 (x z : Fin 2 → F) (f : MvPolynomial (Fin 2) F) :
    eval x (shift86 z f) = eval (x+z) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [shift86]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul]
    simp [shift86, Pi.add_apply]

theorem cancelShift86 (z : Fin 2 → F) (f : MvPolynomial (Fin 2) F) :
    shift86 (-z) (shift86 z f) = f := by
  simp [shift86, bind₁_bind₁, add_assoc]

theorem irrShift86 (z : Fin 2 → F) {f : MvPolynomial (Fin 2) F}
    (hi : Irreducible f) : Irreducible (shift86 z f) := by
  let e : MvPolynomial (Fin 2) F ≃* MvPolynomial (Fin 2) F :=
    { toFun := shift86 z
      invFun := shift86 (-z)
      left_inv := cancelShift86 z
      right_inv := fun f => by simpa using cancelShift86 (-z) f
      map_mul' := map_mul _ }
  exact (MulEquiv.irreducible_iff e).mpr hi

theorem degreeShift86 (z : Fin 2 → F) (f : MvPolynomial (Fin 2) F) :
    (shift86 z f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  apply (totalDegree_mul _ _).trans
  simp only [shift86, bind₁_C_right, totalDegree_C, zero_add, map_pow, bind₁_X_right]
  apply (totalDegree_finset_prod _ _).trans
  apply le_trans _ (le_totalDegree hs)
  apply Finset.sum_le_sum
  intro i _
  apply (totalDegree_pow _ _).trans
  have hh : (X i + C (z i) : MvPolynomial (Fin 2) F).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (by simp)
  simpa using Nat.mul_le_mul_left (s i) hh

end Stage86
