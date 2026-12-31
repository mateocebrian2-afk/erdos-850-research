import Wronskian40
import Hom39
import Common39

namespace Erdos850.N40
open Polynomial Finset Cubic850.N38 Quintic850.N39
noncomputable section
set_option maxHeartbeats 1500000

theorem eulerMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : R[X]) :
    (euler A).map f = euler (A.map f) := by
  simp [euler,Polynomial.map_mul,←derivative_map]

theorem wronskianMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m : ℕ) (A B : R[X]) :
    (wronskian m A B).map f = wronskian m (A.map f) (B.map f) := by
  simp [wronskian,Polynomial.map_mul,Polynomial.map_sub,eulerMap]

theorem eulerScaleComp (A : ℚ[X]) (s h : ℚ) :
    euler (C s * A.comp (C h*X)) = C s * (euler A).comp (C h*X) := by
  simp only [euler,derivative_C_mul,derivative_comp,derivative_X,mul_one,mul_comp,X_comp]
  ring

theorem wronskianScaleComp (m : ℕ) (A B : ℚ[X]) (s h : ℚ) :
    wronskian m (C s*A.comp (C h*X)) (C s*B.comp (C h*X)) =
      C s^2*(wronskian m A B).comp (C h*X) := by
  simp only [wronskian,eulerScaleComp,mul_comp,sub_comp,C_comp]
  ring

theorem homDegree (n : ℕ) (s : Bool) (S : ℤ) :
    (homPoly n s S).natDegree ≤ n := by
  unfold homPoly
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  exact Nat.lt_succ_iff.mp (mem_range.mp hk)

theorem homTop (n : ℕ) (s : Bool) (S : ℤ) :
    (homPoly n s S).coeff n = (coeff n s n:ℤ) := by
  unfold homPoly
  rw [finset_sum_coeff,Finset.sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · rw [coeff_C_mul,Nat.sub_self,pow_zero,mul_one]
    have H := ((monic_X_sub_C S).pow n).coeff_natDegree
    rw [natDegree_pow,natDegree_X_sub_C,mul_one] at H
    rw [H,mul_one]
  · intro k hk hn
    have H : k<n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hn
    have D : ((C ((coeff n s k:ℤ)*S^(n-k))*(X-C S)^k)).natDegree ≤ k := by
      apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    exact coeff_eq_zero_of_natDegree_lt (D.trans_lt H)

theorem homWronskian {n : ℕ} {S : ℤ} (hS : S≠0) :
    wronskian 5 (homPoly n true S) (homPoly n false S) =
      C (-((coeff n true n:ℤ)*(coeff n false n:ℤ))) * (X-C S)^(2*n) := by
  let f := Int.castRingHom ℚ
  let W := wronskian 5 (homPoly n true S) (homPoly n false S)
  have hS' : (S:ℚ)≠0 := by exact_mod_cast hS
  have E : ∃ c : ℚ, W.map f = C c*(X-C (S:ℚ))^(2*n) := by
    unfold W f
    rw [wronskianMap,homMap n true hS,homMap n false hS]
    simp only [if_true,Bool.false_eq_true,if_false]
    rw [wronskianScaleComp,wronskianFormula (by decide : 2≤5),mul_comp,C_comp,pow_comp,sub_comp,X_comp,one_comp,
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
  change f ((wronskian 5 (homPoly n true S) (homPoly n false S)).coeff (2*n))=c at H
  rw [wronskianTop (homDegree n true S) (homDegree n false S),
    homTop,homTop] at H
  apply Polynomial.map_injective (f:=f) (show Function.Injective f from Int.cast_injective)
  change W.map f = _
  rw [hc,←H,Polynomial.map_mul,map_C,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
  rfl

theorem eulerEval {n : ℤ} (A : ℤ[X]) :
    (euler A).eval n = n * A.derivative.eval n := by simp [euler]

theorem wronskianEval (m : ℕ) (A B : ℤ[X]) (T : ℤ) :
    (wronskian m A B).eval T =
      (m:ℤ)*(T*A.derivative.eval T*B.eval T - A.eval T*T*B.derivative.eval T) -
      A.eval T*B.eval T := by
  simp only [wronskian,eval_sub,eval_mul,eval_C,eulerEval]
  ring

/-- A common coefficient divisor remains a divisor of derivative evaluations. -/
theorem dvdDerivEval {d : ℤ} {A : ℤ[X]} (hd : C d∣A) (T : ℤ) :
    d∣A.derivative.eval T := by
  obtain ⟨Q,hQ⟩ := hd
  rw [hQ,derivative_C_mul,eval_mul,eval_C]
  exact dvd_mul_right _ _

theorem dvdEvalOfPoly {d : ℤ} {A : ℤ[X]} (hd : C d∣A) (T : ℤ) :
    d∣A.eval T := by
  obtain ⟨Q,hQ⟩ := hd
  rw [hQ,eval_mul,eval_C]
  exact dvd_mul_right _ _

/-- Any evaluated-pair divisor g, multiplied by any common coefficient
    divisor d, divides the integer Wronskian value. -/
theorem gcdWronskian {d g T : ℤ} {m : ℕ} {A B : ℤ[X]}
    (hdA : C d∣A) (hdB : C d∣B) (hgA : g∣A.eval T) (hgB : g∣B.eval T) :
    d*g ∣ (wronskian m A B).eval T := by
  rw [wronskianEval]
  apply dvd_sub
  · apply dvd_mul_of_dvd_right
    apply dvd_sub
    · have H := mul_dvd_mul (dvdDerivEval hdA T) hgB
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right H _
    · have H := mul_dvd_mul hgA (dvdDerivEval hdB T)
      rw [mul_comm g d] at H
      rw [show A.eval T*T*B.derivative.eval T=T*(A.eval T*B.derivative.eval T) by ring]
      exact dvd_mul_of_dvd_right H _
  · exact mul_dvd_mul (dvdEvalOfPoly hdA T) hgB

theorem homPolyDvd {d : ℤ} {n : ℕ} (s : Bool) (S : ℤ)
    (hd : ∀ k≤n, d∣(coeff n s k:ℤ)) : C d∣homPoly n s S := by
  unfold homPoly
  apply Finset.dvd_sum
  intro k hk
  obtain ⟨z,hz⟩ := hd k (Nat.lt_succ_iff.mp (mem_range.mp hk))
  rw [hz,mul_assoc,map_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem homGcdBound {n : ℕ} {d g S T : ℤ}
    (hS : S≠0) (hd : ∀ s k, k≤n → d∣(coeff n s k:ℤ))
    (hA : g∣homogeneous n (coeff n true) (T-S) S)
    (hB : g∣homogeneous n (coeff n false) (T-S) S) :
    d*g ∣ (coeff n true n:ℤ)*(coeff n false n:ℤ)*(T-S)^(2*n) := by
  rw [←homEval] at hA hB
  have H := gcdWronskian (m:=5) (homPolyDvd true S (hd true))
    (homPolyDvd false S (hd false)) hA hB
  rw [homWronskian hS,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,neg_mul] at H
  exact dvd_neg.mp H

end
end Erdos850.N40
#print axioms Erdos850.N40.homWronskian
#print axioms Erdos850.N40.gcdWronskian
#print axioms Erdos850.N40.homGcdBound
