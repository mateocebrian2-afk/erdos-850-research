import Spread99

/-! Transfer a bound on nonnegative exponents of the same parity to
signed exponents by the reverse triangle inequality. -/
namespace Stage102

theorem boxNat102 {A B W L : ℕ} (hA : 0<A) (h1 : L≤2*A) (h2 : L≤2*B)
    (h3 : ∀ r s e : ℕ, 0<r → r%2=s%2 → r*B≤s*A+e → s*A≤r*B+e → A*L≤r*W+e*A)
    (r s : ℤ) (hne : r≠0 ∨ s≠0) (hp : r%2=s%2) :
    (A:ℤ)*L ≤ |r| *(W:ℤ)+(A:ℤ)* |r*B-s*A| := by
  by_cases hr : r=0
  · subst r
    have hs : (2:ℤ) ≤ |s| := by rw [←Int.natCast_natAbs]; omega
    have hb : (L:ℤ) ≤ 2*A ∧ (L:ℤ) ≤ 2*B := by exact_mod_cast And.intro h1 h2
    simp only [abs_zero, zero_mul, zero_add, zero_sub, abs_neg, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left
      (hb.1.trans
        (mul_le_mul_of_nonneg_right hs (by positivity))) (by positivity)
  have he : |r*(B:ℤ)| - |s*(A:ℤ)| ≤ |r*B-s*A| := abs_sub_abs_le_abs_sub _ _
  have hf : |s*(A:ℤ)| - |r*(B:ℤ)| ≤ |r*B-s*A| := by
    rw [abs_sub_comm (r*(B:ℤ))]
    exact abs_sub_abs_le_abs_sub _ _
  simp only [abs_mul, Nat.abs_cast] at he hf
  let e := (r*B-s*A).natAbs
  have he' : r.natAbs*B≤s.natAbs*A+e := by
    have hh : |r| *(B:ℤ) ≤ |s| *A+|r*B-s*A| := by omega
    unfold e
    simp only [←Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have hf' : s.natAbs*A≤r.natAbs*B+e := by
    have hh : |s| *(A:ℤ) ≤ |r| *B+|r*B-s*A| := by omega
    unfold e
    simp only [←Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have ht := h3 r.natAbs s.natAbs e (by omega) (by omega) he' hf'
  rw [mul_comm e A] at ht
  unfold e at ht
  simp only [←Int.natCast_natAbs]
  exact_mod_cast ht

end Stage102
