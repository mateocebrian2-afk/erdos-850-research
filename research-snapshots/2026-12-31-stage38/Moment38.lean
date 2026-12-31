import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic
namespace Cubic850.N38
open Finset Polynomial
noncomputable section

/-- Barycentric weight at an integer node. -/
def weight (s : Finset ℕ) (i : ℕ) : ℚ :=
  Lagrange.nodalWeight s (fun j : ℕ => (j:ℚ)) i

private theorem nodesInj (s : Finset ℕ) :
    Set.InjOn (fun j : ℕ => (j:ℚ)) s := by
  intro i hi j hj h
  change (i:ℚ) = (j:ℚ) at h
  exact_mod_cast h

theorem basisCoeff {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    (Lagrange.basis s (fun j : ℕ => (j:ℚ)) i).coeff (s.card-1) = weight s i := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
    ← Lagrange.nodal_erase_eq_nodal_div hi, coeff_C_mul]
  have hcard : (s.erase i).card = s.card-1 := card_erase_of_mem hi
  have hm : (Lagrange.nodal (s.erase i) (fun j : ℕ => (j:ℚ))).Monic := Lagrange.nodal_monic
  rw [← hcard, ← Lagrange.natDegree_nodal (v := fun j : ℕ => (j:ℚ)), coeff_natDegree, hm.leadingCoeff, mul_one]
  rfl

/-- The barycentric sum extracts the top interpolation coefficient. -/
theorem weightedCoeff (s : Finset ℕ) (f : ℚ[X]) (hf : f.degree < s.card) :
    ∑ i ∈ s, weight s i * f.eval (i:ℚ) = f.coeff (s.card-1) := by
  have h := Lagrange.eq_interpolate (nodesInj s) hf
  have hc := congrArg (fun p : ℚ[X] => p.coeff (s.card-1)) h
  change f.coeff (s.card-1) = ((Lagrange.interpolate s (fun j : ℕ => (j:ℚ))) (fun i => f.eval (i:ℚ))).coeff (s.card-1) at hc
  rw [Lagrange.interpolate_apply, finset_sum_coeff] at hc
  refine Eq.trans ?_ hc.symm
  apply sum_congr rfl
  intro i hi
  rw [coeff_C_mul,basisCoeff hi,mul_comm]

/-- Exact cancellation of all lower degree polynomial moments of the nodes. -/
theorem weightedMoment (s : Finset ℕ) (f : ℚ[X]) (hf : f.degree < ((s.card-1:ℕ):WithBot ℕ))
    (hs : 0 < s.card) :
    ∑ i ∈ s, weight s i * f.eval (i:ℚ) = 0 := by
  have hf' : f.degree < (s.card:WithBot ℕ) := by
    exact hf.trans (by exact_mod_cast (show s.card-1<s.card by omega))
  rw [weightedCoeff s f hf', coeff_eq_zero_of_degree_lt hf]

/-- The falling factorial (hence binomial coefficient) as a polynomial moment. -/
theorem binomialMoment (s : Finset ℕ) {k : ℕ} (hk : k<s.card-1) :
    ∑ i ∈ s, weight s i * (i.choose k:ℚ) = 0 := by
  let f : ℚ[X] := C ((k.factorial:ℚ)⁻¹) * descPochhammer ℚ k
  have hdeg : f.degree < ((s.card-1:ℕ):WithBot ℕ) := by
    have H : f.natDegree ≤ k := by
      dsimp [f]
      rw [natDegree_C_mul (by positivity : (k.factorial:ℚ)⁻¹ ≠ 0),
        descPochhammer_natDegree]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast H.trans_lt hk)
  have he (i : ℕ) : f.eval (i:ℚ) = (i.choose k:ℚ) := by
    dsimp [f]
    rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial]
    have h := Nat.descFactorial_eq_factorial_mul_choose i k
    rw [h,Nat.cast_mul,← mul_assoc,inv_mul_cancel₀ (by positivity : (k.factorial:ℚ)≠0),one_mul]
  simpa only [he] using weightedMoment s f hdeg (by omega)

/-- At the first surviving order the moment is explicitly nonzero. -/
theorem binomialMomentTop (s : Finset ℕ) (hs : 0 < s.card) :
    ∑ i ∈ s, weight s i * (i.choose (s.card-1):ℚ) =
      ((s.card-1).factorial:ℚ)⁻¹ := by
  let k := s.card-1
  let f : ℚ[X] := C ((k.factorial:ℚ)⁻¹) * descPochhammer ℚ k
  have hnat : f.natDegree = k := by
    dsimp [f]
    rw [natDegree_C_mul (by positivity : (k.factorial:ℚ)⁻¹ ≠ 0),
        descPochhammer_natDegree]
  have hdeg : f.degree < s.card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (show f.natDegree<s.card by rw [hnat]; dsimp [k];omega)
  have he (i : ℕ) : f.eval (i:ℚ) = (i.choose k:ℚ) := by
    dsimp [f]
    rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_assoc,
      inv_mul_cancel₀ (by positivity : (k.factorial:ℚ)≠0),one_mul]
  change ∑ i∈s, weight s i * (i.choose k:ℚ) = (k.factorial:ℚ)⁻¹
  simp_rw [← he]
  rw [weightedCoeff s f hdeg]
  change f.coeff k = _
  dsimp [f]
  have hm : (descPochhammer ℚ k).Monic := monic_descPochhammer ℚ k
  have H := (coeff_natDegree (p:=descPochhammer ℚ k)).trans hm.leadingCoeff
  rw [descPochhammer_natDegree] at H
  rw [coeff_C_mul,H,mul_one]
/-- The sparse barycentric polynomial has a root of order at least #s-1 at 1.
No Padé or hypergeometric theorem is assumed. -/
def sparse (s : Finset ℕ) : ℚ[X] := ∑ i ∈ s, C (weight s i) * X^i

theorem sparseMultiplicity (s : Finset ℕ) :
    (X-1)^(s.card-1) ∣ sparse s := by
  rw [← C_1,X_sub_C_pow_dvd_iff,X_pow_dvd_iff]
  intro k hk
  unfold sparse
  rw [Polynomial.sum_comp,finset_sum_coeff]
  simp_rw [mul_comp,C_comp,pow_comp,X_comp, C_1,coeff_C_mul,coeff_X_add_one_pow]
  exact binomialMoment s hk

theorem sparseTopCoeff (s : Finset ℕ) (hs : 0 < s.card) :
    ((sparse s).comp (X+1)).coeff (s.card-1) = ((s.card-1).factorial:ℚ)⁻¹ := by
  unfold sparse
  rw [Polynomial.sum_comp,finset_sum_coeff]
  simp_rw [mul_comp,C_comp,pow_comp,X_comp,coeff_C_mul,coeff_X_add_one_pow]
  exact binomialMomentTop s hs

theorem sparseNotHigher (s : Finset ℕ) (hs : 0<s.card) :
    ¬ (X-1)^s.card ∣ sparse s := by
  rw [← C_1,X_sub_C_pow_dvd_iff,X_pow_dvd_iff]
  intro h
  have H := h (s.card-1) (by omega)
  rw [C_1,sparseTopCoeff s hs] at H
  exact (by positivity : ((s.card-1).factorial:ℚ)⁻¹ ≠ 0) H

end
end Cubic850.N38
#print axioms Cubic850.N38.weightedMoment
#print axioms Cubic850.N38.sparseMultiplicity
#print axioms Cubic850.N38.sparseNotHigher
