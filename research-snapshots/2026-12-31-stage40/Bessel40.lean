import Wronskian40
namespace Erdos850.N40
open Finset Nat Polynomial
noncomputable section
set_option maxHeartbeats 1500000

/-- Bessel polynomials, with the factor two absorbed into the variable. -/
def besselCoeff (r j : ℕ) : ℕ := r.descFactorial j * (r+j).choose j

theorem besselRec (r j : ℕ) :
    (j+1)*besselCoeff r (j+1) = ((r-j)*(r+j+1))*besselCoeff r j := by
  have E := Nat.succ_mul_choose_eq (r+j) j
  unfold besselCoeff
  rw [Nat.descFactorial_succ,←Nat.add_assoc]
  calc
    _ = (r-j)*r.descFactorial j*((r+j+1).choose (j+1)*(j+1)) := by ring
    _ = _ := by rw [←E,Nat.succ_eq_add_one]; ring

theorem besselRecCast {K : Type*} [CommRing K] (r j : ℕ) :
    ((j:K)+1)*(besselCoeff r (j+1):K) =
      ((r:K)*((r:K)+1)-(j:K)*((j:K)+1))*(besselCoeff r j:K) := by
  by_cases hj : j≤r
  · have H := congrArg (fun x : ℕ => (x:K)) (besselRec r j)
    push_cast [Nat.cast_sub hj] at H
    linear_combination H
  · have E1 : besselCoeff r j=0 := by unfold besselCoeff;rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),zero_mul]
    have E2 : besselCoeff r (j+1)=0 := by unfold besselCoeff;rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),zero_mul]
    rw [E1,E2]; simp

def bessel {K : Type*} [CommRing K] (r : ℕ) (s : K) : K[X] :=
  ∑ j ∈ range (r+1), C (s^j*(besselCoeff r j:K))*X^j

theorem besselDegree {K : Type*} [CommRing K] (r : ℕ) (s : K) :
    (bessel r s).natDegree≤r := by
  unfold bessel
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hj))

theorem besselPolyCoeff {K : Type*} [CommRing K] (r j : ℕ) (s : K) :
    (bessel r s).coeff j=s^j*(besselCoeff r j:K) := by
  unfold bessel
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j∈range (r+1)
  · rw [sum_eq_single_of_mem j hj]
    · simp
    · intro k hk hkj
      simp [Ne.symm hkj,hkj]
  · have E : besselCoeff r j=0 := by
      unfold besselCoeff
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by simp only [mem_range,not_lt] at hj;omega),zero_mul]
    rw [E,Nat.cast_zero,mul_zero]
    apply sum_eq_zero
    intro k hk
    have hne : k≠j := by intro h; exact hj (h ▸ hk)
    simp [hne,Ne.symm hne]

theorem besselConst {K : Type*} [CommRing K] (r : ℕ) (s : K) :
    (bessel r s).coeff 0=1 := by rw [besselPolyCoeff];simp [besselCoeff]

theorem besselEulerODE {K : Type*} [CommRing K] (r : ℕ) {s : K} (hs : s*s=1) :
    euler (euler (bessel r s)) + euler (bessel r s) + C s*(bessel r s).derivative =
      C ((r:K)*((r:K)+1)) * bessel r s := by
  ext j
  simp only [coeff_add,coeff_C_mul,eulerCoeff,coeff_derivative,besselPolyCoeff,Nat.cast_succ]
  rw [pow_succ]
  have E := besselRecCast (K:=K) r j
  -- Cancel the two appearances of the sign.
  calc
    _ = ((j:K)*(j:K)+(j:K))* (s^j*(besselCoeff r j:K)) +
         s^j*(s*s)*(((j:K)+1)*(besselCoeff r (j+1):K)) := by ring
    _ = _ := by rw [hs,mul_one,E];ring

theorem besselODE {K : Type*} [CommRing K] (r : ℕ) {s : K} (hs : s*s=1) :
    X^2*(bessel r s).derivative.derivative + (C (2:K)*X+C s)*(bessel r s).derivative =
      C ((r:K)*((r:K)+1))*bessel r s := by
  rw [←besselEulerODE r hs]
  simp only [euler,derivative_mul,derivative_X,one_mul]
  rw [show C (2:K) = (2:K[X]) from C_eq_natCast 2]
  ring

def besselJ {K : Type*} [CommRing K] (A B : K[X]) : K[X] :=
  X*(euler A*B-A*euler B)+A*B

theorem besselJDegree {K : Type*} [CommRing K] {A B : K[X]} {r : ℕ}
    (hA : A.natDegree≤r) (hB : B.natDegree≤r) : (besselJ A B).natDegree≤2*r := by
  let D := euler A*B-A*euler B
  have hD : D.natDegree≤2*r := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_mul_le_of_le (eulerDegree hA) hB).trans (by omega))
      ((natDegree_mul_le_of_le hA (eulerDegree hB)).trans (by omega)))
  have ht : D.coeff (2*r)=0 := by
    unfold D
    rw [show 2*r=r+r by omega,coeff_sub,coeff_mul_add_eq_of_natDegree_le (eulerDegree hA) hB,
      coeff_mul_add_eq_of_natDegree_le hA (eulerDegree hB),eulerCoeff,eulerCoeff]
    ring
  have hXD : (X*D).natDegree≤2*r := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      rw [coeff_X_mul]
      by_cases h : k=2*r
      · rw [h,ht]
      · exact coeff_eq_zero_of_natDegree_lt (hD.trans_lt (by omega))
  exact (natDegree_add_le _ _).trans (max_le hXD ((natDegree_mul_le_of_le hA hB).trans (by omega)))

theorem besselJDerivative {K : Type*} [CommRing K] {A B : K[X]} {c : K}
    (hA : X^2*A.derivative.derivative+(C (2:K)*X+1)*A.derivative = C c*A)
    (hB : X^2*B.derivative.derivative+(C (2:K)*X-1)*B.derivative = C c*B) :
    (besselJ A B).derivative=0 := by
  have EA : X^2*A.derivative.derivative = C c*A-(C (2:K)*X+1)*A.derivative := eq_sub_of_add_eq hA
  have EB : X^2*B.derivative.derivative = C c*B-(C (2:K)*X-1)*B.derivative := eq_sub_of_add_eq hB
  simp only [besselJ,euler,derivative_add,derivative_sub,derivative_mul,derivative_X,one_mul]
  calc
    _ = (X^2*A.derivative.derivative)*B-A*(X^2*B.derivative.derivative)+
      (C (2:K)*X+1)*A.derivative*B - A*(C (2:K)*X-1)*B.derivative := by
      rw [show C (2:K) = (2:K[X]) from C_eq_natCast 2];ring
    _ = _ := by rw [EA,EB];ring

/-- Wronskian for Bessel pairs over any field in characteristic zero
    or characteristic greater than 2r. -/
theorem besselIdentity {K : Type*} [Field K] (r : ℕ)
    (hchar : ∀ k : ℕ, 0<k → k≤2*r → (k:K)≠0) :
    besselJ (bessel r (1:K)) (bessel r (-1:K)) = 1 := by
  let A := bessel r (1:K)
  let B := bessel r (-1:K)
  let J := besselJ A B
  have H := besselJDerivative
    (A:=A) (B:=B) (c:=(r:K)*((r:K)+1))
    (by simpa [A] using besselODE r (s:=(1:K)) (by simp))
    (by simpa [B,sub_eq_add_neg] using besselODE r (s:=(-1:K)) (by simp))
  have hdeg := besselJDegree (besselDegree r (1:K)) (besselDegree r (-1:K))
  change J = 1
  ext k
  cases k with
  | zero =>
    simp [J,besselJ,coeff_add,coeff_X_mul_zero,mul_coeff_zero,A,B,besselConst]
  | succ k =>
    simp only [coeff_one,Nat.succ_ne_zero,if_false]
    by_cases hk : k+1≤2*r
    · have E := congrArg (fun P : K[X] => P.coeff k) H
      change J.derivative.coeff k = (0:K[X]).coeff k at E
      rw [coeff_derivative,coeff_zero] at E
      exact (mul_eq_zero.mp E).resolve_right (by simpa using hchar (k+1) (by omega) hk)
    · exact coeff_eq_zero_of_natDegree_lt (show J.natDegree < k+1 from hdeg.trans_lt (by omega))

theorem besselNoCommonRoot {K : Type*} [Field K] (r : ℕ)
    (hchar : ∀ k : ℕ, 0<k → k≤2*r → (k:K)≠0) (x : K) :
    ¬ ((bessel r (1:K)).eval x=0 ∧ (bessel r (-1:K)).eval x=0) := by
  rintro ⟨ha,hb⟩
  have E := congrArg (Polynomial.eval x) (besselIdentity r hchar)
  simp only [besselJ,euler,eval_add,eval_sub,eval_mul,eval_X,eval_one,ha,hb,mul_zero,zero_mul,sub_zero,add_zero] at E
  exact zero_ne_one E

end
end Erdos850.N40
#print axioms Erdos850.N40.besselODE
#print axioms Erdos850.N40.besselIdentity
#print axioms Erdos850.N40.besselNoCommonRoot
