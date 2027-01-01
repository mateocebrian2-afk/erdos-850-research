import Newton76

namespace Stage80
open Cubic850.N21 Stage76
set_option maxHeartbeats 1500000

/-- Two powers whose exponents agree modulo nine agree modulo 27. -/
theorem twentySeven80 {T : ℤ} (hT : T ≡ 1 [ZMOD 3]) {k g : ℕ} (h : k%9=g%9) :
    (27:ℤ) ∣ T^k-T^g := by
  have h9 : T^9 ≡ 1 [ZMOD 27] := by
    have H := nine76 hT (k:=3) (g:=0) rfl
    rw [pow_zero] at H
    obtain ⟨z,hz⟩ := H
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(z+9*z^2+27*z^3),?_⟩
    rw [show T^9 = (T^3)^3 by rw [←pow_mul],show T^3 = 1+9*z by omega]
    ring
  have hh (i : ℕ) : T^i ≡ T^(i%9) [ZMOD 27] := by
    have H := (h9.pow (i/9)).mul_left (T^(i%9))
    rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at H
    exact H
  have H := hh k
  rw [h] at H
  exact ((hh g).trans H.symm).dvd

/-- The extra counts record the indices i < g congruent to k modulo
    three and nine, respectively. A differentiated factor pays for all
    three powers using the scale 3^(2*f) and the 3 already in the step. -/
theorem residue80 {T : ℤ} (hT : T ≡ 1 [ZMOD 3]) (k f g : ℕ) :
    (3:ℤ)^(g+(g+2-k%3)/3+(g+8-k%9)/9) ∣ (3:ℤ)^(2*f) * col T g k f := by
  have hh (i : ℕ) : T^i ≡ 1 [ZMOD 3] := by simpa only [one_pow] using hT.pow i
  induction g generalizing f with
  | zero =>
    rw [show 0+(0+2-k%3)/3+(0+8-k%9)/9=0 by omega,pow_zero]
    exact one_dvd _
  | succ g ih =>
    rw [col,step,mul_add]
    apply dvd_add
    · rw [mul_left_comm]
      by_cases h : k%9=g%9
      · have h' : k%3=g%3 := by omega
        rw [show g+1+(g+1+2-k%3)/3+(g+1+8-k%9)/9 =
          3+(g+(g+2-k%3)/3+(g+8-k%9)/9) by omega,pow_add]
        exact mul_dvd_mul (twentySeven80 hT h) (ih f)
      by_cases h' : k%3=g%3
      · rw [show g+1+(g+1+2-k%3)/3+(g+1+8-k%9)/9 =
          2+(g+(g+2-k%3)/3+(g+8-k%9)/9) by omega,pow_add]
        exact mul_dvd_mul (nine76 hT h') (ih f)
      · rw [show g+1+(g+1+2-k%3)/3+(g+1+8-k%9)/9 =
          1+(g+(g+2-k%3)/3+(g+8-k%9)/9) by omega,pow_add,pow_one]
        exact mul_dvd_mul ((hh g).trans (hh k).symm).dvd (ih f)
    · cases f with
      | zero => simp
      | succ f =>
        rw [if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
        apply (pow_dvd_pow (3:ℤ) (show g+1+(g+1+2-k%3)/3+(g+1+8-k%9)/9 ≤
          3+(g+(g+2-k%3)/3+(g+8-k%9)/9) by omega)).trans
        rw [pow_add,show 2*(f+1) = 2*f+2 by omega,pow_add (3:ℤ) (2*f),
          show (3:ℤ)^(2*f) * 3^2 * (3*T^k * col T g k f) =
             (3^3*T^k) * (3^(2*f) * col T g k f) by ring]
        exact mul_dvd_mul (dvd_mul_right _ _) (ih f)

/-- Uniform three-layer weight for Newton columns. -/
theorem col80 {T : ℤ} (hT : T ≡ 1 [ZMOD 3]) (k f g : ℕ) :
    (3:ℤ)^(g+g/3+g/9) ∣ (3:ℤ)^(2*f) * Cubic850.N21.col T g k f := by
  exact (pow_dvd_pow _ (show g+g/3+g/9 ≤ g+(g+2-k%3)/3+(g+8-k%9)/9 by omega)).trans
    (residue80 hT k f g)

end Stage80
#print axioms Stage80.twentySeven80
#print axioms Stage80.residue80
#print axioms Stage80.col80
