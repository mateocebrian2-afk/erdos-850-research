import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace OddMultiplierLeftSingle

-- Once the factors z±1 have been assigned, the two possible signs are exact.
theorem square_factor_plus (z U R : ℤ)
    (h1 : z-1=2*U) (h2 : z+1=2*R) : R=U+1 := by omega
theorem square_factor_minus (z U R : ℤ)
    (h1 : z-1=2*R) (h2 : z+1=2*U) :
    R=U-1 ∧ z=2*U-1 := by omega

-- If the factor with 2-adic valuation one were pure 2, no odd factor
-- can occur in the other factor.
theorem wrong_factor_assignment (z W R : ℤ)
    (hz : 1<z) (hW : 4≤W) (hR : 3≤R)
    (h : (z-1=2 ∧ z+1=W*R) ∨ (z+1=2 ∧ z-1=W*R)) : False := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hh := mul_nonneg (show 0≤W-4 by omega) (show 0≤R-3 by omega)
    nlinarith
  · omega

theorem upper_sign_mod4 : ∀ R U : Fin 4,
    R=3 → U=0 → R≠U+1 := by decide

theorem three_power_mod8 (h : ℕ) :
    (3:Fin 8)^h=1 ∨ (3:Fin 8)^h=3 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ]
    rcases ih with H | H
    · rw [H]; decide
    · rw [H]; decide

theorem three_power_not_seven (h : ℕ) : (3:Fin 8)^h≠7 := by
  rcases three_power_mod8 h with H | H
  · rw [H]; decide
  · rw [H]; decide

theorem three_odd_power (k : ℕ) :
    (3:Fin 8)^(2*k+1)=3 := by
  rw [pow_succ,pow_mul]
  have H : (3:Fin 8)^2=1 := by decide
  rw [H,one_pow,one_mul]

theorem two_power_mod8 (j : ℕ) (hj : 3≤j) :
    (2:Fin 8)^j=0 := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, j=3+k := ⟨j-3, by omega⟩
  rw [hk,pow_add]
  have H : (2:Fin 8)^3=0 := by decide
  rw [H,zero_mul]

theorem minus_chart_impossible (j h : ℕ) (hj : 3≤j)
    (H : (2:Fin 8)^j=(3:Fin 8)^h+1) : False := by
  rw [two_power_mod8 j hj] at H
  rcases three_power_mod8 h with K | K
  · rw [K] at H; contradiction
  · rw [K] at H; contradiction

theorem plus_chart_odd_impossible (j k : ℕ) (hj : 3≤j)
    (H : (2:Fin 8)^j+1=(3:Fin 8)^(2*k+1)) : False := by
  rw [two_power_mod8 j hj,three_odd_power k] at H
  contradiction

-- Residue pair table: the exponent masks for residue 1 and 7.
-- u,v are the two odd residues; the powers below only record parity.
def allowed (u v : Fin 8) : Prop :=
    (u=1 ∧ v=7) ∨ (u=7 ∧ v=1) ∨ (u=7 ∧ v=7)

theorem residue_mask (u v : Fin 8) :
    (u=1 ∨ u=3 ∨ u=5 ∨ u=7) →
    (v=1 ∨ v=3 ∨ v=5 ∨ v=7) →
    (u=7 ∨ v=7 ∨ u*v=7) →
    (u=1 ∨ v=1 ∨ u*v=1) →
    allowed u v := by
  unfold allowed
  fin_cases u <;> fin_cases v <;> decide

theorem center25 : (24:ℕ)+1=5^2 := by decide
theorem center49 : (48:ℕ)+1=7^2 := by decide
theorem chart_r7 : 2^(4+1)*(7:ℕ)+2=2*113 := by decide
theorem chart_r7_prime : Nat.Prime 113 := by norm_num
theorem chart_r31 : 2^(6+1)*(31:ℕ)+2=5*794 := by decide
theorem chart_r31_left (a : ℕ) : (2:Fin 5)*((31:Fin 5)^a+1)=4 := by
  have H : (31:Fin 5)=1 := by decide
  rw [H,one_pow]
  decide

-- A nonzero negative square cannot be a square when -1 is a nonresidue.
theorem negative_square_obstruction {F : Type*} [Field F]
    (v z : F) (hv : v≠0) (hneg : ¬ IsSquare (-1:F))
    (h : z*z= -(v*v)) : False := by
  apply hneg
  refine ⟨z/v, ?_⟩
  field_simp
  linear_combination -h

theorem all_square_factors {F : Type*} [Field F] (a b : F)
    (ha : IsSquare a) (hb : IsSquare b) : IsSquare (a*b) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨x*y, ?_⟩
  rw [hx,hy]
  ring

-- The two difference-of-squares factors are coprime under the exact
-- coprimality hypotheses of Section 4.
theorem coprime_difference_factors (A B : ℤ)
    (h : IsCoprime A B) (hodd : IsCoprime (A-B) 2) :
    IsCoprime (A-B) (A+B) := by
  obtain ⟨u,v,huv⟩ := h
  obtain ⟨s,t,hst⟩ := hodd
  refine ⟨s+t*(u-v),t*(u+v),?_⟩
  calc
    (s+t*(u-v))*(A-B)+(t*(u+v))*(A+B) =
      s*(A-B)+t*(2*(u*A+v*B)) := by ring
    _ = 1 := by rw [huv]; simpa using hst

theorem two_factor_nonresidues {F : Type*} [Field F] (A B : F)
    (hB : B=0) (hA : ¬ IsSquare A) :
    ¬ IsSquare (A-B) ∧ ¬ IsSquare (A+B) := by
  simpa [hB] using And.intro hA hA

#print axioms coprime_difference_factors
#print axioms two_factor_nonresidues
#print axioms square_factor_plus
#print axioms square_factor_minus
#print axioms wrong_factor_assignment
#print axioms upper_sign_mod4
#print axioms three_power_mod8
#print axioms three_power_not_seven
#print axioms three_odd_power
#print axioms two_power_mod8
#print axioms minus_chart_impossible
#print axioms plus_chart_odd_impossible
#print axioms residue_mask
#print axioms center25
#print axioms center49
#print axioms chart_r7
#print axioms chart_r7_prime
#print axioms chart_r31
#print axioms chart_r31_left
#print axioms negative_square_obstruction
#print axioms all_square_factors

end OddMultiplierLeftSingle
