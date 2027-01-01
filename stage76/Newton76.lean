import Newton21

namespace Stage76
open Cubic850.N21

/-- Two powers whose exponents agree modulo three agree modulo nine. -/
theorem nine76 {T : ℤ} (hT : T ≡ 1 [ZMOD 3]) {k g : ℕ} (h : k%3=g%3) :
    (9:ℤ) ∣ T^k-T^g := by
  have h3 : T^3 ≡ 1 [ZMOD 9] := by
    obtain ⟨z,hz⟩ := hT.symm.dvd
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(z+3*z^2+3*z^3),?_⟩
    rw [show T = 1+3*z by omega]
    ring
  have hh (i : ℕ) : T^i ≡ T^(i%3) [ZMOD 9] := by
    have H := (h3.pow (i/3)).mul_left (T^(i%3))
    rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at H
    exact H
  have H := hh k
  rw [h] at H
  exact ((hh g).trans H.symm).dvd

/-- The extra count records precisely the indices i < g congruent to k
    modulo three. In a differentiated factor, 3^f contributes the extra
    power regardless of the residue of i. -/
theorem residue76 {T : ℤ} (hT : T ≡ 1 [ZMOD 3]) (k f g : ℕ) :
    (3:ℤ)^(g+(g+2-k%3)/3) ∣ (3:ℤ)^f * col T g k f := by
  have hh (i : ℕ) : T^i ≡ 1 [ZMOD 3] := by simpa only [one_pow] using hT.pow i
  induction g generalizing f with
  | zero =>
    rw [show 0+(0+2-k%3)/3=0 by omega,pow_zero]
    exact one_dvd _
  | succ g ih =>
    rw [col,step,mul_add]
    apply dvd_add
    · rw [mul_left_comm]
      by_cases h : k%3=g%3
      · rw [show g+1+(g+1+2-k%3)/3 = 2+(g+(g+2-k%3)/3) by omega,pow_add]
        exact mul_dvd_mul (nine76 hT h) (ih f)
      · rw [show g+1+(g+1+2-k%3)/3 = 1+(g+(g+2-k%3)/3) by omega,pow_add,pow_one]
        exact mul_dvd_mul ((hh g).trans (hh k).symm).dvd (ih f)
    · cases f with
      | zero => simp
      | succ f =>
        rw [if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
        apply (pow_dvd_pow (3:ℤ) (show g+1+(g+1+2-k%3)/3 ≤ 2+(g+(g+2-k%3)/3) by omega)).trans
        rw [pow_add,pow_succ (3:ℤ) f,
          show (3:ℤ)^f * 3 * (3*T^k * col T g k f) =
             (3^2*T^k) * (3^f * col T g k f) by ring]
        exact mul_dvd_mul (dvd_mul_right _ _) (ih f)

/-- Every block of three Newton factors yields an additional factor of 3
    after the rows of derivative order f have been scaled by 3^f. -/
theorem col76 {T : ℤ} (hT : T ≡ 1 [ZMOD 3]) (k f g : ℕ) :
    (3:ℤ)^(g+g/3) ∣ (3:ℤ)^f * Cubic850.N21.col T g k f := by
  exact (pow_dvd_pow _ (show g+g/3 ≤ g+(g+2-k%3)/3 by omega)).trans
    (residue76 hT k f g)

end Stage76
#print axioms Stage76.nine76
#print axioms Stage76.residue76
#print axioms Stage76.col76
