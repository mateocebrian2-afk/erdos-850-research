import Det38
import Mathlib.Algebra.Polynomial.Derivative
namespace Erdos850.N40
open Polynomial Finset Cubic850.N38
noncomputable section
set_option maxHeartbeats 1500000

/-- Euler derivative, with the same degree bound as the input. -/
def euler {R : Type*} [CommSemiring R] (P : R[X]) : R[X] := X * P.derivative

theorem eulerCoeff {R : Type*} [CommSemiring R] (P : R[X]) (k : ℕ) :
    (euler P).coeff k = (k:R)*P.coeff k := by
  cases k with
  | zero => simp [euler]
  | succ k => simp [euler,coeff_X_mul,coeff_derivative,mul_comm]

theorem eulerDegree {R : Type*} [CommSemiring R] {P : R[X]} {n : ℕ}
    (h : P.natDegree ≤ n) : (euler P).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [eulerCoeff,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hk),mul_zero]

/-- Works over any commutative ring, including modular reductions. -/
def wronskian {R : Type*} [CommRing R] (m : ℕ) (A B : R[X]) : R[X] :=
  C (m:R) * (euler A * B - A * euler B) - A*B

theorem wronskianDegree {R : Type*} [CommRing R] {m n : ℕ} {A B : R[X]}
    (ha : A.natDegree ≤ n) (hb : B.natDegree ≤ n) :
    (wronskian m A B).natDegree ≤ 2*n := by
  unfold wronskian
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    apply max_le <;> first | exact (natDegree_mul_le_of_le (eulerDegree ha) hb).trans (by omega) |
      exact (natDegree_mul_le_of_le ha (eulerDegree hb)).trans (by omega)
  · exact (natDegree_mul_le_of_le ha hb).trans (by omega)

theorem wronskianTop {R : Type*} [CommRing R] {m n : ℕ} {A B : R[X]}
    (ha : A.natDegree ≤ n) (hb : B.natDegree ≤ n) :
    (wronskian m A B).coeff (2*n) = -(A.coeff n * B.coeff n) := by
  rw [show 2*n=n+n by omega,wronskian,coeff_sub,coeff_C_mul,coeff_sub,
    coeff_mul_add_eq_of_natDegree_le (eulerDegree ha) hb,
    coeff_mul_add_eq_of_natDegree_le ha (eulerDegree hb),
    coeff_mul_add_eq_of_natDegree_le ha hb,eulerCoeff,eulerCoeff]
  ring

theorem derivativeOrder {R : Type*} [CommRing R] {F : R[X]} {k : ℕ}
    (h : (X-1)^(k+1) ∣ F) : (X-1)^k ∣ F.derivative := by
  obtain ⟨Q,hQ⟩ := h
  rw [hQ,derivative_mul,derivative_pow_succ]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem wronskianComp {R : Type*} [CommRing R] {m : ℕ} (hm : 0<m) (A B : R[X]) :
    (wronskian m A B).comp (X^m) =
      X * ((A.comp (X^m) - X * B.comp (X^m)).derivative) * B.comp (X^m)
       - (A.comp (X^m) - X * B.comp (X^m)) *
         (B.comp (X^m) + X * (B.comp (X^m)).derivative) := by
  have E : X * (X:R[X])^(m-1) = X^m := by
    rw [←pow_succ',show m-1+1=m by omega]
  simp only [wronskian,euler,sub_comp,mul_comp,C_comp,X_comp,
    derivative_sub,derivative_mul,derivative_X,one_mul,derivative_comp,derivative_X_pow]
  calc
    _ = _ := by
      -- Expose the factors X * X^(m-1) in the chain rule.
      have H : X * (C (m:R) * X^(m-1)) = C (m:R)*X^m := by
        rw [←E]; ring
      rw [show X * (C (m:R) * X^(m-1) * A.derivative.comp (X^m) -
          (B.comp (X^m) + X * (C (m:R) * X^(m-1) * B.derivative.comp (X^m)))) =
          (X*(C (m:R)*X^(m-1)))*A.derivative.comp (X^m) -
          X*B.comp (X^m) - X*((X*(C (m:R)*X^(m-1)))*B.derivative.comp (X^m)) by ring]
      rw [H]
      rw [show X * (C (m:R)*X^(m-1) * B.derivative.comp (X^m)) =
        (X*(C (m:R)*X^(m-1)))*B.derivative.comp (X^m) by ring,H]
      ring

theorem wronskianCompDvd {m n : ℕ} (hm : 2≤m) :
    (X-1)^(2*n) ∣ (wronskian m (padeA m n) (padeB m n)).comp (X^m) := by
  rw [wronskianComp (by omega)]
  have H := padeOrder (m:=m) (n:=n) hm
  have HD := derivativeOrder (k:=2*n) H
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right HD _) _)
    (dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ (by omega)) H) _)

/-- Exact Wronskian for all m≥2, all n≥0, including n=0. -/
theorem wronskianFormula {m n : ℕ} (hm : 2≤m) :
    wronskian m (padeA m n) (padeB m n) =
      C (-((padeA m n).coeff n * (padeB m n).coeff n)) * (X-1)^(2*n) := by
  let W := wronskian m (padeA m n) (padeB m n)
  have Wtop : W.coeff (2*n) = -((padeA m n).coeff n * (padeB m n).coeff n) :=
    wronskianTop (degA m n) (degB m n)
  change W = _
  rw [←Wtop]
  by_cases h : W=0
  · rw [h]; simp
  have hcomp : W.comp (X^m) ≠ 0 := by
    intro H
    -- use injectivity of composition by a nonconstant polynomial
    exact h (by
      have E := natDegree_comp (p:=W) (q:=(X:ℚ[X])^m)
      rw [H,natDegree_zero,natDegree_pow,natDegree_X,mul_one] at E
      have W0 : W.natDegree=0 := by
        rcases mul_eq_zero.mp E.symm with h|h
        · exact h
        · omega
      rw [eq_C_of_natDegree_eq_zero W0,C_comp] at H
      rw [eq_C_of_natDegree_eq_zero W0,H])
  have H : (X-1)^(2*n) ∣ W.comp (X^m) := wronskianCompDvd hm
  rw [←C_1,←le_rootMultiplicity_iff hcomp,compOrder (by omega) h] at H
  obtain ⟨Q,hQ⟩ := (le_rootMultiplicity_iff h).mp H
  have hQ0 : Q≠0 := by intro hz; rw [hz,mul_zero] at hQ; contradiction
  have Hd := wronskianDegree (m:=m) (degA m n) (degB m n)
  change W.natDegree≤2*n at Hd
  rw [hQ,((monic_X_sub_C (1:ℚ)).pow (2*n)).natDegree_mul' hQ0,natDegree_pow,natDegree_X_sub_C,mul_one] at Hd
  have Hq : Q.natDegree=0 := by omega
  have Eq := eq_C_of_natDegree_eq_zero Hq
  have E : W = C (Q.coeff 0)*(X-1)^(2*n) := by rw [hQ,Eq,C_1,mul_comm];simp
  have Etop : W.coeff (2*n)=Q.coeff 0 := by
    have Hm : ((X-(1:ℚ[X]))^(2*n)).Monic := (monic_X_sub_C (1:ℚ)).pow _
    have Hdeg : ((X-(1:ℚ[X]))^(2*n)).natDegree=2*n := by
      rw [←C_1,natDegree_pow,natDegree_X_sub_C,mul_one]
    have HH := Hm.coeff_natDegree
    rw [Hdeg] at HH
    rw [E,coeff_C_mul,HH,mul_one]
  rw [Etop]
  exact E

end
end Erdos850.N40

#print axioms Erdos850.N40.wronskianFormula
