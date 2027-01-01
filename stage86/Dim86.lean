import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace Stage86
open MvPolynomial Finset Module
noncomputable section

private theorem sumTwo86 (m : Fin 2 →₀ ℕ) :
    m.sum (fun _ n => n) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

/-- Index the monomial of exponents (a,b) by row a+b+1 and column a. -/
private def triangle86 (D : ℕ) :
    {m : Fin 2 →₀ ℕ | m.sum (fun _ n => n) ≤ D} ≃ (Σ i : Fin (D+2), Fin i.val) where
  toFun m := ⟨⟨m.val 0 + m.val 1 + 1, by
    have hm := m.property
    rw [Set.mem_setOf, sumTwo86] at hm
    omega⟩, ⟨m.val 0, by dsimp; omega⟩⟩
  invFun x := ⟨Finsupp.equivFunOnFinite.symm ![x.2.val, x.1.val - 1 - x.2.val], by
    rw [Set.mem_setOf, sumTwo86]
    simp
    omega⟩
  left_inv m := by
    ext i
    fin_cases i <;> simp
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    change j < i at hj
    apply Sigma.ext
    · ext
      simp
      omega
    · apply (Fin.heq_ext_iff (by simp; omega)).mpr
      simp

theorem twoDim86 (F : Type) [Field F] (D : ℕ) :
    2*finrank F (restrictTotalDegree (Fin 2) F D) = (D+1)*(D+2) := by
  let b := (basisRestrictSupport F _).reindex (triangle86 D)
  unfold restrictTotalDegree
  rw [finrank_eq_card_basis b, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) (D+2), mul_comm, sum_range_id_mul_two]
  simp [mul_comm]

theorem dim86 (F : Type) [Field F] (D : ℕ) :
    finrank F (restrictTotalDegree (Fin 2) F D) = (D+1)*(D+2)/2 := by
  have := twoDim86 F D
  omega

variable {F : Type} [Field F]

/-- Evaluation on a finite set of points, at the chosen degree cutoff. -/
def eval86 (S : Finset (Fin 2 → F)) (D : ℕ) :
    restrictTotalDegree (Fin 2) F D →ₗ[F] (↥S → F) where
  toFun f x := eval x.val f.val
  map_add' f g := by ext x; exact map_add (eval x.val) f.val g.val
  map_smul' c f := by
    ext x
    change eval x.val (c • f.val) = c * eval x.val f.val
    rw [smul_eq_C_mul, map_mul, eval_C]


private theorem separator86 (x y : Fin 2 → F) :
    ∃ f : MvPolynomial (Fin 2) F,
      f.totalDegree ≤ 1 ∧ eval x f = 1 ∧ (x ≠ y → eval y f = 0) := by
  by_cases h : x = y
  · exact ⟨C 1, by simp, by simp, fun h' => (h' h).elim⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨C ((x i-y i)⁻¹) * (X i - C (y i)), ?_, ?_, ?_⟩
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_sub _ _).trans (by simp)
  · simp [sub_ne_zero.mpr hi]
  · simp

theorem evalSurj86 (S : Finset (Fin 2 → F)) {D : ℕ} (h : S.card ≤ D) :
    Function.Surjective (eval86 S D) := by
  classical
  choose L hL hx hy using (fun x y : S => separator86 x.val y.val)
  let P (x : S) := ∏ y : S, L x y
  have hp (x : S) : (P x).totalDegree ≤ D := by
    refine (totalDegree_finset_prod _ _).trans ?_
    have ht := sum_le_sum (s:=univ) (fun y _ => hL x y)
    exact ht.trans (by simpa using h)
  have he (x y : S) : eval y.val (P x) = if x=y then 1 else 0 := by
    unfold P
    rw [map_prod]
    split_ifs with hxy
    · subst y
      exact prod_eq_one (fun i _ => hx x i)
    · exact prod_eq_zero (mem_univ y) (hy x y (fun h => hxy (Subtype.ext h)))
  intro z
  let Q : MvPolynomial (Fin 2) F := ∑ x : S, C (z x) * P x
  have hQ : Q ∈ restrictTotalDegree (Fin 2) F D := by
    rw [mem_restrictTotalDegree]
    apply totalDegree_finsetSum_le
    intro x _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hp x)
  refine ⟨⟨Q,hQ⟩, ?_⟩
  ext y
  change eval y.val Q = z y
  simp [Q, map_sum, he]

end
end Stage86
#print axioms Stage86.twoDim86
#print axioms Stage86.dim86
#print axioms Stage86.evalSurj86
