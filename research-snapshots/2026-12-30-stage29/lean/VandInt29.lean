import Bloques26
import Primos27
namespace Cubic850.N29
open Finset Matrix Polynomial
variable {N W : ℕ} {S : Fin W → ℕ}
abbrev Ix := Momentos26.Ix (N:=N) (S:=S)

/-- Integral Vandermonde identity for the binomial basis. -/
theorem binomial_det_int {M : ℕ} (a : Fin M → ℕ) :
    (∏ i : Fin M, (i.val.factorial:ℤ)) *
      (Matrix.of fun i j : Fin M => ((a j).choose i.val:ℤ)).det =
      (Matrix.vandermonde fun j => (a j:ℤ)).det := by
  rw [←Matrix.det_mul_column]
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun j => (a j:ℤ))
    (fun i : Fin M => descPochhammer ℤ i.val)
    (fun i => descPochhammer_natDegree ℤ i.val)
    (fun i => monic_descPochhammer ℤ i.val)
  rw [h,← Matrix.det_transpose]
  congr 1
  ext i j : 1
  simp only [Matrix.transpose_apply,Matrix.of_apply]
  rw [descPochhammer_eval_eq_descFactorial,← Nat.cast_mul,←Nat.descFactorial_eq_factorial_mul_choose]

theorem natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi,Int.natAbs_mul,ih]

/-- Every nonzero masked summand, after multiplication by the row factorials,
has absolute value equal to a product of integer Vandermonde determinants.
No field division or approximation is used. -/
theorem maskVand (e : Ix (N:=N) (S:=S)) (t u : ℕ)
    (l m : Fin N → ℕ) (g : Fin N → Fin W)
    (hd : (N27.mask (N27.binom t u e l m) (fun i => (e i).1) g).det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin N), (∀ j, (e (σ j)).1 = g j) ∧
      (N27.fac e * (N27.mask (N27.binom t u e l m) (fun i => (e i).1) g).det).natAbs =
        ∏ k : Fin W, (Matrix.vandermonde fun f : Fin (S k) =>
          ((t*l (Momentos26.col e σ k f) + u*m (Momentos26.col e σ k f):ℕ):ℤ)).det.natAbs := by
  classical
  let A := N27.binom t u e l m
  let b := fun i : Fin N => (e i).1
  obtain ⟨σ,hσ⟩ := N27.permOfNonzeroInt A b g hd
  refine ⟨σ,hσ,?_⟩
  let B : Matrix (Fin N) (Fin N) ℤ := of fun i j => N27.mask A b g (σ i) j
  have hb : B.BlockTriangular g := by
    intro i j hij
    change (if b (σ i) = g j then A (σ i) j else 0) = 0
    rw [hσ,if_neg (ne_of_gt hij)]
  have hB : B.det.natAbs = (N27.mask A b g).det.natAbs := by
    change ((N27.mask A b g).submatrix σ id).det.natAbs = _
    rw [det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [hs]
  have hblock (k : Fin W) :
      (B.toSquareBlock g k).det =
        (Matrix.of fun i j : Fin (S k) =>
          ((t*l (Momentos26.col e σ k j)+u*m (Momentos26.col e σ k j)).choose i.val:ℤ)).det := by
    let h := Momentos26.indexblock e σ hσ k
    rw [←Matrix.det_reindex_self h.symm]
    congr 1
    ext i j : 1
    change (if b (σ (Momentos26.col e σ k i)) = g (Momentos26.col e σ k j) then
      A (σ (Momentos26.col e σ k i)) (Momentos26.col e σ k j) else 0) = _
    have hi : e (σ (Momentos26.col e σ k i)) = ⟨k,i⟩ := by simp [Momentos26.col]
    have hj : e (σ (Momentos26.col e σ k j)) = ⟨k,j⟩ := by simp [Momentos26.col]
    rw [←hσ (Momentos26.col e σ k j)]
    unfold b
    rw [hi,hj]
    simp only [if_true]
    unfold A N27.binom E24.interp
    simp only [Matrix.of_apply,mul_one]
    rw [hi]
  have hfac : N27.fac e = ∏ k : Fin W, ∏ f : Fin (S k),(f.val.factorial:ℤ) := by
    unfold N27.fac
    exact (e.prod_comp (fun j : (k : Fin W) × Fin (S k) => (j.2.val.factorial:ℤ))).trans (Fintype.prod_sigma _)
  change (N27.fac e*(N27.mask A b g).det).natAbs = _
  rw [Int.natAbs_mul,←hB,hb.det_fintype,natAbs_prod, hfac,natAbs_prod,←prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  rw [←Int.natAbs_mul,hblock,binomial_det_int]

end Cubic850.N29
#print axioms Cubic850.N29.maskVand
