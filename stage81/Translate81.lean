import Mathlib.LinearAlgebra.Lagrange

namespace Stage81
open Polynomial Finset

/-- At every node with the prescribed shifted value we get a root of
    z P(X+u) - P(X). Its leading coefficient is nonzero for z ≠ 1. -/
theorem translate81 (P : ℚ[X]) (u z : ℚ) (S : Finset ℚ)
    (hp : P ≠ 0) (hz : z ≠ 1)
    (h : ∀ a ∈ S, z * P.eval (a+u) = P.eval a) :
    S.card ≤ P.natDegree := by
  by_contra! hsmall
  let Q := C z * P.comp (X + C u)
  have ht : (X + C u).natDegree ≠ 0 := by simp
  have hQ : Q.natDegree ≤ P.natDegree := by
    apply (natDegree_C_mul_le _ _).trans
    simp [natDegree_comp]
  have hdeg : (P.natDegree : WithBot ℕ) < (S.card : WithBot ℕ) := by
    exact WithBot.coe_lt_coe.mpr hsmall
  have heq : Q = P := by
    apply eq_of_degrees_lt_of_eval_finset_eq S _ (degree_le_natDegree.trans_lt hdeg)
    · intro a ha
      simpa only [Q, eval_mul, eval_C, eval_comp, eval_add, eval_X] using h a ha
    · exact degree_le_natDegree.trans_lt ((WithBot.coe_le_coe.mpr hQ).trans_lt hdeg)
  have hlead := congrArg Polynomial.leadingCoeff heq
  rw [show Q = C z * P.comp (X+C u) by rfl, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_comp ht, leadingCoeff_X_add_C, one_pow, mul_one] at hlead
  apply hz
  exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp) (hlead.trans (one_mul _).symm)

/-- On any set of exactly deg P + 1 nodes the last coefficient of
    the Lagrange interpolant recovers the leading coefficient of P. -/
theorem lagrange81 (P : ℚ[X]) (S : Finset ℚ) (hp : P ≠ 0)
    (hs : S.card = P.natDegree+1) :
    ∑ k ∈ S, P.eval k / (∏ h ∈ S.erase k, (k-h)) ≠ 0 := by
  have hd : P.degree < S.card := by
    rw [degree_eq_natDegree hp,hs]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  have he := Lagrange.eq_interpolate (v:=id) Function.injective_id.injOn hd
  have hlead := congrArg (fun Q : ℚ[X] => Q.coeff P.natDegree) he
  simp only [coeff_natDegree,Lagrange.interpolate_apply,finset_sum_coeff,coeff_C_mul,
    id_eq] at hlead
  have hsum : P.leadingCoeff = ∑ k ∈ S, P.eval k / (∏ h ∈ S.erase k, (k-h)) := by
    refine hlead.trans (sum_congr rfl ?_)
    intro k hk
    have hc : (Lagrange.nodal (S.erase k) (id : ℚ → ℚ)).natDegree = P.natDegree := by
      rw [Lagrange.natDegree_nodal,card_erase_of_mem hk,hs,Nat.add_sub_cancel]
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hk,
      ← Lagrange.nodal_erase_eq_nodal_div hk,coeff_C_mul,← hc,coeff_natDegree,
      Lagrange.nodal_monic.leadingCoeff,mul_one,Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
      Lagrange.eval_nodal,div_eq_mul_inv]
    rfl
  rw [← hsum]
  exact leadingCoeff_ne_zero.mpr hp

/-- For data on E with a prescribed translate on S, some size strictly
    larger than |S| works for every subset of that size. In particular
    one can keep the smallest n nodes in E. -/
theorem retain81 (E S : Finset ℚ) (u z : ℚ) (f : ℚ → ℚ) (hz : z ≠ 1)
    (hf : ∃ a ∈ E, f a ≠ 0) (hS : S ⊆ E)
    (h : ∀ a ∈ S, a+u ∈ E ∧ z * f (a+u) = f a) :
    ∃ n : ℕ, S.card < n ∧ n ≤ E.card ∧ ∀ T ⊆ E, T.card = n →
      ∑ k ∈ T, f k / (∏ j ∈ T.erase k, (k-j)) ≠ 0 := by
  let P := Lagrange.interpolate E id f
  have he (a : ℚ) (ha : a ∈ E) : P.eval a = f a :=
    Lagrange.eval_interpolate_at_node f (v:=id) Function.injective_id.injOn ha
  have hp : P ≠ 0 := by
    obtain ⟨a,ha,hne⟩ := hf
    intro hzero
    apply hne
    rw [← he a ha,hzero,eval_zero]
  have hdeg := translate81 P u z S hp hz (by
    intro a ha
    obtain ⟨hau,hf'⟩ := h a ha
    rw [he _ hau,he _ (hS ha),hf'])
  have ht : P.degree < E.card :=
    Lagrange.degree_interpolate_lt f (v:=id) Function.injective_id.injOn
  rw [degree_eq_natDegree hp] at ht
  have ht' : P.natDegree < E.card := WithBot.coe_lt_coe.mp ht
  refine ⟨P.natDegree+1, Nat.lt_succ_of_le hdeg, ht', ?_⟩
  intro T hTE hT hzero
  apply lagrange81 P T hp hT
  refine (sum_congr rfl ?_).trans hzero
  intro k hk
  rw [he k (hTE hk)]

end Stage81

#print axioms Stage81.translate81
#print axioms Stage81.lagrange81
#print axioms Stage81.retain81
