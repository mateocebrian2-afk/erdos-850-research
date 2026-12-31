import Hom41
import Large40
namespace Erdos850.N41
open Polynomial Finset Cubic850.N38 Quintic850.N39 Erdos850.N40
noncomputable section
set_option maxHeartbeats 1500000
theorem primeHomDegree (m n : ℕ) (s : Bool) (S : ℤ) :
    (primeHomPoly m n s S).natDegree ≤ n := by
  unfold primeHomPoly
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  exact Nat.lt_succ_iff.mp (mem_range.mp hk)

theorem primeHomTop (m n : ℕ) (s : Bool) (S : ℤ) :
    (primeHomPoly m n s S).coeff n = (primeCoeff m n s n:ℤ) := by
  unfold primeHomPoly
  rw [finset_sum_coeff,Finset.sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · rw [coeff_C_mul,Nat.sub_self,pow_zero,mul_one]
    have H := ((monic_X_sub_C S).pow n).coeff_natDegree
    rw [natDegree_pow,natDegree_X_sub_C,mul_one] at H
    rw [H,mul_one]
  · intro k hk hn
    have H : k<n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hn
    have D : ((C ((primeCoeff m n s k:ℤ)*S^(n-k))*(X-C S)^k)).natDegree ≤ k := by
      apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    exact coeff_eq_zero_of_natDegree_lt (D.trans_lt H)

theorem primeHomWronskian {m n : ℕ} (hm : m.Prime) {S : ℤ} (hS : S≠0) :
    wronskian m (primeHomPoly m n true S) (primeHomPoly m n false S) =
      C (-((primeCoeff m n true n:ℤ)*(primeCoeff m n false n:ℤ))) * (X-C S)^(2*n) := by
  let f := Int.castRingHom ℚ
  let W := wronskian m (primeHomPoly m n true S) (primeHomPoly m n false S)
  have hS' : (S:ℚ)≠0 := by exact_mod_cast hS
  have E : ∃ c : ℚ, W.map f = C c*(X-C (S:ℚ))^(2*n) := by
    unfold W f
    rw [wronskianMap,primeHomMap hm n true hS,primeHomMap hm n false hS]
    simp only [if_true,Bool.false_eq_true,if_false]
    rw [wronskianScaleComp,wronskianFormula hm.two_le,mul_comp,C_comp,pow_comp,sub_comp,X_comp,one_comp,
      show C ((S:ℚ)⁻¹)*X-1=C ((S:ℚ)⁻¹)*(X-C (S:ℚ)) by
        rw [mul_sub,←map_mul,inv_mul_cancel₀ hS',map_one],
      mul_pow]
    simp only [←map_pow,←mul_assoc,←map_mul]
    exact ⟨_,rfl⟩
  obtain ⟨c,hc⟩ := E
  have H := congrArg (fun P : ℚ[X] => P.coeff (2*n)) hc
  change (W.map f).coeff (2*n) = (C c*(X-C (S:ℚ))^(2*n)).coeff (2*n) at H
  rw [coeff_map,coeff_C_mul] at H
  have Hm := ((monic_X_sub_C (S:ℚ)).pow (2*n)).coeff_natDegree
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at Hm
  rw [Hm,mul_one] at H
  change f ((wronskian m (primeHomPoly m n true S) (primeHomPoly m n false S)).coeff (2*n))=c at H
  rw [wronskianTop (primeHomDegree m n true S) (primeHomDegree m n false S),
    primeHomTop,primeHomTop] at H
  apply Polynomial.map_injective (f:=f) (show Function.Injective f from Int.cast_injective)
  change W.map f = _
  rw [hc,←H,Polynomial.map_mul,map_C,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
  rfl

theorem primeHomPolyDvd {d : ℤ} {m n : ℕ} (s : Bool) (S : ℤ)
    (hd : ∀ k≤n, d∣(primeCoeff m n s k:ℤ)) : C d∣primeHomPoly m n s S := by
  unfold primeHomPoly
  apply Finset.dvd_sum
  intro k hk
  obtain ⟨z,hz⟩ := hd k (Nat.lt_succ_iff.mp (mem_range.mp hk))
  rw [hz,mul_assoc,map_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem primeHomGcdBound {m n : ℕ} (hm : m.Prime) {d g S T : ℤ}
    (hS : S≠0) (hd : ∀ s k, k≤n → d∣(primeCoeff m n s k:ℤ))
    (hA : g∣homogeneous n (primeCoeff m n true) (T-S) S)
    (hB : g∣homogeneous n (primeCoeff m n false) (T-S) S) :
    d*g ∣ (primeCoeff m n true n:ℤ)*(primeCoeff m n false n:ℤ)*(T-S)^(2*n) := by
  rw [←primeHomEval] at hA hB
  have H := gcdWronskian (m:=m) (primeHomPolyDvd true S (hd true))
    (primeHomPolyDvd false S (hd false)) hA hB
  rw [primeHomWronskian hm hS,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,neg_mul] at H
  exact dvd_neg.mp H

end
end Erdos850.N41
#print axioms Erdos850.N41.primeHomWronskian
#print axioms Erdos850.N41.primeHomGcdBound
