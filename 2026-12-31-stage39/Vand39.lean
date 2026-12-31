import Integral39
import Coeff38
namespace Quintic850.N39
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1000000

def UPoly (a b : ℚ) (n : ℕ) : ℚ[X] :=
  ∑ j ∈ range (n+1), C (Ring.choose a j*Ring.choose b (n-j))*X^j

def ZPoly (a b : ℚ) (n : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n+1), C (Ring.choose a k*Ring.choose (a+b-k) (n-k))*X^k

/-- Finite generalized Vandermonde change of variable, with X=U-1. -/
theorem vandermondeShift (a b : ℚ) (n : ℕ) :
    (UPoly a b n).comp (X+1)=ZPoly a b n := by
  ext k
  unfold UPoly ZPoly
  simp only [Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,finset_sum_coeff,coeff_C_mul,
    coeff_X_add_one_pow,coeff_X_pow]
  by_cases hk : k≤n
  · have H : (∑ j ∈ range (n+1),
        Ring.choose a j * Ring.choose b (n-j)*(j.choose k:ℚ)) =
      Ring.choose a k * Ring.choose (a+b-k) (n-k) := by
      conv_lhs => rw [show n+1=k+(n-k+1) by omega,sum_range_add]
      have E : (∑ j ∈ range k, Ring.choose a j * Ring.choose b (n-j)*(j.choose k:ℚ))=0 := by
        apply sum_eq_zero
        intro j hj
        rw [Nat.choose_eq_zero_of_lt (mem_range.mp hj),Nat.cast_zero,mul_zero]
      rw [E,zero_add]
      have H' : (∑ j ∈ range (n-k+1), Ring.choose a (k+j)*Ring.choose b (n-(k+j))*((k+j).choose k:ℚ)) =
          Ring.choose a k * ∑ j ∈ range (n-k+1), Ring.choose (a-k) j*Ring.choose b (n-k-j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        have E' := Ring.choose_smul_choose a (Nat.le_add_right k j)
        simp only [nsmul_eq_mul, Nat.add_sub_cancel_left] at E'
        calc
          _ = (((k+j).choose k:ℚ)*Ring.choose a (k+j))*Ring.choose b (n-(k+j)) := by ring
          _ = _ := by rw [E',show n-(k+j)=n-k-j by omega]; ring
      rw [H']
      congr 1
      rw [show a+b-(k:ℚ)=a-k+b by ring,Ring.add_choose_eq (n-k) (Commute.all _ _),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [H]
    rw [sum_eq_single k]
    · simp
    · intro j hj hne
      simp [hne.symm]
    · intro h
      exact False.elim (h (mem_range.mpr (by omega)))
  · have E : (∑ j ∈ range (n+1), Ring.choose a j*Ring.choose b (n-j)*(j.choose k:ℚ))=0 := by
      apply sum_eq_zero
      intro j hj
      rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hj;omega),Nat.cast_zero,mul_zero]
    rw [E]
    symm
    apply sum_eq_zero
    intro j hj
    have H : j≠k := by have := mem_range.mp hj;omega
    simp [H.symm]

end
end Quintic850.N39
#print axioms Quintic850.N39.vandermondeShift
