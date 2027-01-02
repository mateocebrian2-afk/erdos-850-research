import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace ThreeTermSpectral

-- Turn a pointwise price certificate into its exact finite weighted inequality.
theorem sum_price {ι : Type*} (s : Finset ι)
    (w p h d : ι → ℝ) (lam : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hp : ∀ i ∈ s, p i + h i - d i ≤ lam) :
    (∑ i ∈ s, (p i + h i - d i) * w i) ≤
      lam * ∑ i ∈ s, w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hp i hi) (hw i hi)

-- Small primes and the left endpoint are accounted for by C1,C2.
theorem truncation_transfer {T P M D A theta lam C0 C1 C2 : ℝ}
    (hP : A*T-C0 ≤ P) (hM : theta*T-C1 ≤ M)
    (hprice : P+M-D ≤ lam*T+C2) :
    (A+theta-lam)*T-(C0+C1+C2) ≤ D := by linarith

theorem r3_cut {T D : ℝ} (hT : 100000≤T)
    (h : (45517/50000:ℝ)*T-620≤D) : (9/10:ℝ)*T<D := by linarith

theorem r6_cut {T D : ℝ} (hT : 100000≤T)
    (h : (41679/50000:ℝ)*T-869≤D) : (82/100:ℝ)*T<D := by linarith

theorem r9_cut {T D : ℝ} (hT : 100000≤T)
    (h : (24629/50000:ℝ)*T-1078≤D) : (48/100:ℝ)*T<D := by linarith

theorem r13_cut {T D : ℝ} (hT : 100000≤T)
    (h : (2241/50000:ℝ)*T-1420≤D) : (3/100:ℝ)*T<D := by linarith

theorem endpoint_exponent_cut {T : ℝ} (hT : 20000≤T)
    (h : (7272/1000000:ℝ)*T≤128) : False := by linarith

-- The abstract valuation-profile obstruction has normalized radical 1,
-- and normalized log-height 1 at each of the three positions.
theorem balanced_profile :
    0 < (997/2997:ℚ) ∧ 0 < (2/2997:ℚ) ∧
    3*((997/2997:ℚ)+(2/2997:ℚ))=1 ∧
    (997/2997:ℚ)+1000*(2/2997:ℚ)=1 := by norm_num

#print axioms sum_price
#print axioms truncation_transfer
#print axioms r3_cut
#print axioms r6_cut
#print axioms r9_cut
#print axioms r13_cut
#print axioms endpoint_exponent_cut
#print axioms balanced_profile
end ThreeTermSpectral
