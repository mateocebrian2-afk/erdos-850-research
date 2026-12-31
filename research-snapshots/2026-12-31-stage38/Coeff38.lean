import Products38
namespace Cubic850.N38
open Finset Polynomial
noncomputable section

def common (m n : ℕ) : ℚ := block m (-1) n * block m 1 n

def scale (m n j : ℕ) : ℚ :=
  (m:ℚ)^n*(j.factorial:ℚ)*((n-j).factorial:ℚ)

/-- Product form of binom(n+1/m,j) binom(n-1/m,n-j). -/
def aCoeff (m n j : ℕ) : ℚ :=
  tailBlock m 1 n j * tailBlock m (-1) n (n-j) / scale m n j

/-- Product form of binom(n-1/m,j) binom(n+1/m,n-j). -/
def bCoeff (m n j : ℕ) : ℚ :=
  tailBlock m (-1) n j * tailBlock m 1 n (n-j) / scale m n j

theorem blockPos {m n : ℕ} (hm : 2≤m) {e : ℚ} (he : -1≤e) :
    0 < block m e n := by
  apply prod_pos
  intro i hi
  have H : (2:ℚ)≤(m:ℚ) := by exact_mod_cast hm
  have I : 0≤(i:ℚ) := by positivity
  nlinarith
theorem commonPos {m n : ℕ} (hm : 2≤m) : 0 < common m n :=
  mul_pos (blockPos hm (by norm_num)) (blockPos hm (by norm_num))

theorem scaleNe {m n j : ℕ} (hm : 2≤m) : scale m n j ≠ 0 := by
  have H : 0<(m:ℚ) := by exact_mod_cast (show 0<m by omega)
  unfold scale
  positivity

theorem weightEq (m n x : ℕ) : weight (nodes m n) x = (denom m n x)⁻¹ := by
  unfold weight Lagrange.nodalWeight denom
  rw [prod_inv_distrib]

theorem leftIdentity {m n j : ℕ} (hm : 2≤m) (hj : j≤n) :
    denom m n (m*j) * aCoeff m n j = -common m n := by
  rw [denomLeft hm hj,aCoeff]
  have H : (m:ℚ)^n*(j.factorial:ℚ)*((n-j).factorial:ℚ)=scale m n j := rfl
  have T1 := tailBlockCombine m 1 hj
  have T2 := tailBlockCombine m (-1) (show n-j≤n by omega)
  rw [show n-(n-j)=j by omega] at T2
  calc
    _ = -(scale m n j) * (tailBlock m (-1) n (n-j)*block m (-1) j) *
      (tailBlock m 1 n j*block m 1 (n-j)) / scale m n j := by unfold scale; ring
    _ = _ := by rw [T1,T2,common]; field_simp [scaleNe (n:=n) (j:=j) hm]

theorem rightIdentity {m n j : ℕ} (hm : 2≤m) (hj : j≤n) :
    denom m n (m*j+1) * bCoeff m n j = common m n := by
  rw [denomRight hm hj,bCoeff]
  have T1 := tailBlockCombine m (-1) hj
  have T2 := tailBlockCombine m 1 (show n-j≤n by omega)
  rw [show n-(n-j)=j by omega] at T2
  calc
    _ = scale m n j * (tailBlock m (-1) n j*block m (-1) (n-j)) *
      (tailBlock m 1 n (n-j)*block m 1 j) / scale m n j := by unfold scale; ring
    _ = _ := by rw [T1,T2,common]; field_simp [scaleNe (n:=n) (j:=j) hm]

theorem leftCoeffEq {m n j : ℕ} (hm : 2≤m) (hj : j≤n) :
    aCoeff m n j = -common m n * weight (nodes m n) (m*j) := by
  have H := leftIdentity hm hj
  have H' : denom m n (m*j) ≠ 0 := by
    intro hz; rw [hz,zero_mul] at H
    have := commonPos (n:=n) hm
    linarith
  rw [weightEq,← H,mul_assoc,mul_comm (aCoeff m n j),←mul_assoc,mul_inv_cancel₀ H',one_mul]

theorem rightCoeffEq {m n j : ℕ} (hm : 2≤m) (hj : j≤n) :
    bCoeff m n j = common m n * weight (nodes m n) (m*j+1) := by
  have H := rightIdentity hm hj
  have H' : denom m n (m*j+1) ≠ 0 := by
    intro hz; rw [hz,zero_mul] at H
    have := commonPos (n:=n) hm
    linarith
  rw [weightEq,← H,mul_assoc,mul_comm (bCoeff m n j),←mul_assoc,mul_inv_cancel₀ H',one_mul]

def padeA (m n : ℕ) : ℚ[X] :=
  ∑ j ∈ range (n+1), C (aCoeff m n j)*X^j

def padeB (m n : ℕ) : ℚ[X] :=
  ∑ j ∈ range (n+1), C (bCoeff m n j)*X^j

theorem padeAEq {m n : ℕ} (hm : 2≤m) :
    padeA m n = C (-common m n) * leftPoly m n := by
  unfold padeA leftPoly
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [leftCoeffEq hm (by have := mem_range.mp hj;omega),map_mul,mul_assoc]

theorem padeBEq {m n : ℕ} (hm : 2≤m) :
    padeB m n = C (-common m n) * rightPoly m n := by
  unfold padeB rightPoly
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [rightCoeffEq hm (by have := mem_range.mp hj;omega),←mul_assoc,← map_mul]
  congr 2
  ring

theorem padeOrder {m n : ℕ} (hm : 2≤m) :
    (X-1)^(2*n+1) ∣ (padeA m n).comp (X^m)-X*(padeB m n).comp (X^m) := by
  rw [padeAEq hm,padeBEq hm,mul_comp,mul_comp,C_comp]
  rw [show X*(C (-common m n)*(rightPoly m n).comp (X^m)) =
    C (-common m n)*(X*(rightPoly m n).comp (X^m)) by ring,←mul_sub]
  exact dvd_mul_of_dvd_right (sparsePadéOrder hm) _

theorem padeExact {m n : ℕ} (hm : 2≤m) :
    ¬ (X-1)^(2*n+2) ∣ (padeA m n).comp (X^m)-X*(padeB m n).comp (X^m) := by
  rw [padeAEq hm,padeBEq hm,mul_comp,mul_comp,C_comp]
  rw [show X*(C (-common m n)*(rightPoly m n).comp (X^m)) =
    C (-common m n)*(X*(rightPoly m n).comp (X^m)) by ring,←mul_sub]
  intro H
  have hc : -common m n ≠ 0 := by have := commonPos (n:=n) hm; linarith
  have H' := dvd_mul_of_dvd_right H (C ((-common m n)⁻¹))
  rw [←mul_assoc,←map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at H'
  exact sparsePadéExact hm H'
end
end Cubic850.N38
#print axioms Cubic850.N38.padeOrder
#print axioms Cubic850.N38.padeExact
