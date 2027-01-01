import Index79
import Mathlib.Data.Nat.Choose.Sum

namespace Stage79
open Finset
set_option maxHeartbeats 1500000

/-- Bounding the full absolute coefficient sum by the binomial mass
    and one factor K for each omitted node. -/
theorem mass79 (K : ℕ) (A : Finset ℕ) (hA : A ⊆ range (K+1)) :
    ∑ k ∈ range (K+1), |coeff79 K A k| ≤ (2:ℤ)^K * (K:ℤ)^A.card := by
  have hs : ∑ k ∈ range (K+1), (K.choose k:ℤ) = (2:ℤ)^K := by
    exact_mod_cast Nat.sum_range_choose K
  rw [←hs,sum_mul]
  apply sum_le_sum
  intro k hk
  have hk' := mem_range.mp hk
  unfold coeff79
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (Int.natCast_nonneg _),abs_prod]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  rw [←prod_const]
  apply prod_le_prod
  · exact fun _ _ => abs_nonneg _
  · intro j hj
    have := mem_range.mp (hA hj)
    exact abs_le.mpr ⟨by omega,by omega⟩

/-- The maximum monomial on the rectangle bounds every row,
    including the last partial block in the univariate indexing. -/
theorem rectSize79 (u m r : ℕ) (x y : ℤ)
    (hr : 0<r) (hru : r<u) (hx : 1≤x) (hy : 1≤y) :
    let K := u*m+r-1
    |rect79 u m r x y| ≤ (2:ℤ)^K * (K:ℤ)^((u-r)*m) * x^(r-1) * y^m := by
  let K := u*m+r-1
  let A := holes79 u m r
  have hx0 : 0≤x := by omega
  have hy0 : 0≤y := by omega
  have hK : K+1=u*m+r := by unfold K;omega
  have ha : A ⊆ range (K+1) := by
    rw [hK]
    exact filter_subset _ _
  have hmass : (∑ j ∈ range (m+1), ∑ i ∈ range r, |coeff79 K A (u*j+i)|)
      ≤ (2:ℤ)^K * (K:ℤ)^((u-r)*m) := by
    have H := mass79 K A ha
    rw [show A.card=(u-r)*m from holesCard79 _ _ _ hru,hK] at H
    rw [←blocks79 (fun k => |coeff79 K A k|) u m r hru]
    apply le_trans _ H
    apply sum_le_sum
    intro k _
    split
    · exact le_rfl
    · exact abs_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hmass (show 0≤x^(r-1) by positivity))
    (show 0≤y^m by positivity))
  unfold rect79
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro j _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg hx0,abs_of_nonneg hy0]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega : i≤r-1)) (abs_nonneg _))
    (pow_le_pow_right₀ hy (Nat.sub_le m j)) (by positivity) (by positivity)

end Stage79
#print axioms Stage79.mass79
#print axioms Stage79.rectSize79
