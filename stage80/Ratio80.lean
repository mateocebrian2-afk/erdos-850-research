import Coeff79

namespace Stage80
open Finset Stage79
set_option maxHeartbeats 1500000

theorem coeff_ne80 (K i : ℕ) (A : Finset ℕ) (hi : i≤K) (ha : i∉A) :
    coeff79 K A i ≠ 0 := by
  unfold coeff79
  apply mul_ne_zero (mul_ne_zero (by simp) (by exact_mod_cast (Nat.choose_pos hi).ne'))
  apply prod_ne_zero_iff.mpr
  intro h hh
  exact sub_ne_zero.mpr (by exact_mod_cast (show i ≠ h from fun e => ha (e.symm ▸ hh)))

/- Replacing zero factors by one lets us pass through omitted nodes. -/
private def dist80 (k h : ℕ) : ℤ := max 1 |(k:ℤ)-h|

private theorem distPos80 (k h : ℕ) : 0 ≤ dist80 k h :=
  le_trans (by norm_num) (le_max_left _ _)

private def regular80 (K : ℕ) (A : Finset ℕ) (k : ℕ) : ℤ :=
  (K.choose k:ℤ) * ∏ h ∈ A, dist80 k h

private theorem absCoeff80 (K i : ℕ) (A : Finset ℕ) (ha : i∉A) :
    |coeff79 K A i| = regular80 K A i := by
  unfold coeff79 regular80
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (Int.natCast_nonneg (K.choose i)),abs_prod]
  congr 1
  apply prod_congr rfl
  intro h hh
  have hn : i ≠ h := fun e => ha (e.symm ▸ hh)
  simp only [dist80,abs_eq_max_neg]
  exact (max_eq_right (by omega)).symm

/- In the ratio at k and k+1 the factors to the left only decrease it.
   To the right the full product telescopes to K-k. -/
private theorem product80 (k : ℕ) (A : Finset ℕ) (K : ℕ) (hK : k+1≤K) :
    (∏ h ∈ (range (K+1)).filter (· ∈ A), dist80 k h) ≤
      ((K:ℤ)-k) * ∏ h ∈ (range (K+1)).filter (· ∈ A), dist80 (k+1) h := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [show ((k+1:ℕ):ℤ)-k = 1 by omega,one_mul]
    apply prod_le_prod
    · exact fun _ _ => distPos80 _ _
    · intro h hh
      have := mem_range.mp (mem_filter.mp hh).1
      simp only [dist80,abs_eq_max_neg]
      omega
  | succ M hM ih =>
    rw [prod_filter,prod_filter] at ih
    rw [prod_filter,prod_filter,prod_range_succ _ (M+1),prod_range_succ _ (M+1)]
    by_cases h : M+1 ∈ A
    · rw [if_pos h,if_pos h,
        show dist80 k (M+1)=↑(M+1:ℕ)-(k:ℤ) by simp only [dist80,abs_eq_max_neg]; omega,
        show dist80 (k+1) (M+1)=(M:ℤ)-k by simp only [dist80,abs_eq_max_neg]; omega]
      exact (mul_le_mul_of_nonneg_right ih (by omega)).trans_eq (by ring)
    · rw [if_neg h,if_neg h,mul_one,mul_one]
      apply ih.trans
      apply mul_le_mul_of_nonneg_right (by omega)
      exact prod_nonneg (fun _ _ => by split; exact distPos80 _ _; norm_num)

private theorem step80 (K k : ℕ) (A : Finset ℕ) (hk : k+1≤K) (hs : A ⊆ range (K+1)) :
    regular80 K A k ≤ (K:ℤ)*regular80 K A (k+1) := by
  have hA : (range (K+1)).filter (· ∈ A) = A := by
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hx => hs hx
  have hh := product80 k A K hk
  rw [hA] at hh
  have he : (K.choose k:ℤ)*((K:ℤ)-k) = ((k:ℤ)+1)*(K.choose (k+1):ℤ) := by
    have H := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_succ_right_eq K k)
    dsimp only at H
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at H
    exact H.symm.trans (mul_comm _ _)
  have H := mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg (K.choose k))
  rw [←mul_assoc,he,mul_assoc] at H
  exact H.trans (mul_le_mul_of_nonneg_right (by omega) (mul_nonneg (Int.natCast_nonneg _)
    (prod_nonneg (fun _ _ => distPos80 _ _))))

private theorem inc80 (K i j : ℕ) (A : Finset ℕ) (hij : i≤j) (hj : j≤K)
    (hs : A ⊆ range (K+1)) :
    regular80 K A i ≤ (K:ℤ)^(j-i)*regular80 K A j := by
  induction j,hij using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show k+1-i=k-i+1 by omega,pow_succ,mul_assoc]
    exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left
      (step80 K k A hj hs) (by positivity))

private theorem reflect80 (K k : ℕ) (A : Finset ℕ) (hk : k≤K) (hs : A ⊆ range (K+1)) :
    regular80 K (A.image (K-·)) (K-k) = regular80 K A k := by
  unfold regular80
  rw [Nat.choose_symm hk,prod_image]
  · congr 1
    apply prod_congr rfl
    intro h hh
    have := mem_range.mp (hs hh)
    simp only [dist80,abs_eq_max_neg]
    omega
  · intro a ha b hb
    have := mem_range.mp (hs ha)
    have := mem_range.mp (hs hb)
    change K-a=K-b → a=b
    omega

/-- The factor from the binomial coefficient cancels the telescoping
    factor in the regularized product. This bound holds even if some
    or all nodes strictly between i and j are omitted. -/
theorem ratioSharp80 (K i j : ℕ) (A : Finset ℕ) (hi : i≤K) (hj : j≤K)
    (ha : i∉A) (hb : j∉A) (hs : A ⊆ range (K+1)) :
    |coeff79 K A i| ≤ (K:ℤ)^(i-j+(j-i)) * |coeff79 K A j| := by
  rw [absCoeff80 K i A ha,absCoeff80 K j A hb]
  rcases le_total i j with hij|hji
  · rw [Nat.sub_eq_zero_of_le hij,zero_add]
    exact inc80 K i j A hij hj hs
  · have hs' : A.image (K-·) ⊆ range (K+1) := by
      intro h hh
      obtain ⟨x,_,rfl⟩ := mem_image.mp hh
      exact mem_range.mpr (by omega)
    rw [←reflect80 K i A hi hs,←reflect80 K j A hj hs,
      show i-j+(j-i) = K-j-(K-i) by omega]
    exact inc80 K (K-i) (K-j) _ (by omega) (by omega) hs'

theorem ratio80 (K i j : ℕ) (A : Finset ℕ) (hi : i≤K) (hj : j≤K)
    (ha : i∉A) (hb : j∉A) (hs : A ⊆ range (K+1)) (hK : 1≤K) :
    |coeff79 K A i| ≤ (K:ℤ)^(3*(i-j+(j-i))) * |coeff79 K A j| := by
  apply (ratioSharp80 K i j A hi hj ha hb hs).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by omega) (by omega)) (abs_nonneg _)

end Stage80
#print axioms Stage80.coeff_ne80
#print axioms Stage80.ratioSharp80
#print axioms Stage80.ratio80
