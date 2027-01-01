import Coeff79

namespace Stage79
open Finset
set_option maxHeartbeats 1500000

/-- Ratio of consecutive omitted-node products. A new factor on the
right changes the upper bound from M-k to M+1-k by exact cancellation. -/
private theorem productRatio79 (k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h₁ : ¬P k) (h₂ : ¬P (k+1)) (K : ℕ) (hK : k+1≤K) :
    |∏ h ∈ (range (K+1)).filter P, ((k:ℤ)-h)| ≤
      ((K:ℤ)-k) * |∏ h ∈ (range (K+1)).filter P, (((k+1:ℕ):ℤ)-h)| := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [show ((k+1:ℕ):ℤ)-k = 1 by omega,one_mul,abs_prod,abs_prod]
    apply prod_le_prod
    · exact fun _ _ => abs_nonneg _
    · intro i hi
      obtain ⟨hl,hh⟩ := mem_filter.mp hi
      have := mem_range.mp hl
      have hi' : i<k := by
        have hne : i≠k := fun he => h₁ (he ▸ hh)
        have hne' : i≠k+1 := fun he => h₂ (he ▸ hh)
        omega
      rw [abs_of_nonneg (by omega : (k:ℤ)-i ≥ 0), abs_of_nonneg (by omega : ((k+1:ℕ):ℤ)-i ≥ 0)]
      omega
  | succ M hM ih =>
    rw [prod_filter,prod_filter] at ih
    rw [prod_filter,prod_filter,prod_range_succ _ (M+1),prod_range_succ _ (M+1),abs_mul,abs_mul]
    by_cases h : P (M+1)
    · rw [if_pos h,if_pos h,abs_of_nonpos (by omega : (k:ℤ) - ↑(M+1:ℕ) ≤ 0),
        abs_of_nonpos (by omega : ((k+1:ℕ):ℤ)-↑(M+1:ℕ) ≤ 0)]
      have hh := mul_le_mul_of_nonneg_right ih
        (show 0≤-((k:ℤ)-↑(M+1:ℕ)) by omega)
      refine hh.trans_eq ?_
      push_cast
      ring
    · rw [if_neg h,if_neg h,abs_one,mul_one,mul_one]
      exact ih.trans (mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _))

/-- The factor K-k cancels from the binomial ratio. -/
theorem coeffRatio79 (k K : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h₁ : ¬P k) (h₂ : ¬P (k+1)) (hK : k+1≤K) :
    |coeff79 K ((range (K+1)).filter P) k| ≤
      ((k:ℤ)+1) * |coeff79 K ((range (K+1)).filter P) (k+1)| := by
  have he : (K.choose k:ℤ)*((K:ℤ)-k) = ((k:ℤ)+1)*(K.choose (k+1):ℤ) := by
    have H := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_succ_right_eq K k)
    dsimp only at H
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at H
    exact H.symm.trans (mul_comm _ _)
  unfold coeff79
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (Int.natCast_nonneg (K.choose k)),
    abs_of_nonneg (Int.natCast_nonneg (K.choose (k+1)))]
  have H := mul_le_mul_of_nonneg_left (productRatio79 k P h₁ h₂ K hK)
    (Int.natCast_nonneg (K.choose k))
  rw [←mul_assoc,he,mul_assoc] at H
  exact H

private theorem toBlocks79 (u r m k : ℕ) (hru : r<u) :
    (∏ h ∈ (range (u*m+r)).filter (fun h => r ≤ h%u), ((k:ℤ)-h)) =
    ∏ h ∈ range (u*m), if r≤h%u then (k:ℤ)-h else 1 := by
  rw [prod_filter,prod_range_add]
  refine (congrArg (fun x : ℤ => _ * x) ?_).trans (mul_one _) 
  apply prod_eq_one
  intro i hi
  have hir := mem_range.mp hi
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega),if_neg (by omega)]

private theorem blockSign79 (u r m k : ℕ) (he : Even r) (hru : r<u)
    (hk : k<u*m+r) :
    0 < (-1:ℤ)^u *
      (∏ i ∈ range u, if r≤(u*m+i)%u then (k:ℤ)-↑(u*m+i:ℕ) else 1) := by
  have hpow : (-1:ℤ)^u = ∏ _i ∈ range u, (-1:ℤ) := by simp
  rw [hpow,←prod_mul_distrib]
  let f := fun i : ℕ => (-1:ℤ) * (if r≤(u*m+i)%u then (k:ℤ)-↑(u*m+i:ℕ) else 1)
  change 0<∏ i ∈ range u, f i
  have H : (∏ i ∈ range r, f i) = 1 := by
    calc
      _ = ∏ _i ∈ range r, (-1:ℤ) := by
        apply prod_congr rfl
        intro i hi
        have hir := mem_range.mp hi
        unfold f
        rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega),if_neg (by omega),mul_one]
      _ = 1 := by rw [prod_const,card_range,he.neg_one_pow]
  rw [show u=r+(u-r) by omega,prod_range_add,H,one_mul]
  apply prod_pos
  intro i hi
  have hir := mem_range.mp hi
  unfold f
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega),if_pos (by omega),neg_one_mul]
  omega

/-- For each retained column in an odd position (starting at zero),
    all higher complete rows have even length. Their signs cancel. -/
theorem coeffOdd79 (u m r j i : ℕ) (he : Even r) (hru : r<u)
    (hj : j≤m) (hi : i<r) (ho : Odd i) :
    0 < coeff79 (u*m+r-1) ((range (u*m+r)).filter (fun h => r ≤ h%u)) (u*j+i) := by
  have hc : u*j+i≤u*m+r-1 := by have := Nat.mul_le_mul_left u hj; omega
  have hch : (0:ℤ)<((u*m+r-1).choose (u*j+i):ℤ) := by exact_mod_cast Nat.choose_pos hc
  unfold coeff79
  rw [mul_right_comm,toBlocks79 u r m (u*j+i) hru]
  apply mul_pos _ hch
  clear hch hc
  induction m, hj using Nat.le_induction with
  | base =>
    have hpar : Even (u*j+r-1-(u*j+i)) := by
      have := Nat.even_iff.mp he
      have := Nat.odd_iff.mp ho
      apply Nat.even_iff.mpr
      omega
    rw [hpar.neg_one_pow,one_mul]
    apply prod_pos
    intro k hk
    have := mem_range.mp hk
    split <;> omega
  | succ m hm ih =>
    have hk : u*j+i<u*m+r := by have := Nat.mul_le_mul_left u hm; omega
    have hg : u*(m+1)+r-1-(u*j+i) = u*m+r-1-(u*j+i)+u := by
      rw [Nat.mul_succ]
      omega
    rw [hg,pow_add,Nat.mul_succ,prod_range_add,mul_mul_mul_comm]
    exact mul_pos ih (blockSign79 u r m (u*j+i) he hru hk)

/-- Pairing terms in any even-length row. -/
private theorem evenSum79 (f : ℕ → ℤ) (r : ℕ) (hr : 2≤r) (he : Even r)
    (hp : ∀ i : ℕ, Even i → i+1<r → 0<f i + f (i+1)) :
    0 < ∑ i ∈ range r, f i := by
  obtain ⟨s,hs⟩ := he
  rw [←two_mul] at hs
  subst r
  have hs : 1≤s := by omega
  clear hr
  induction s,hs using Nat.le_induction with
  | base =>
    rw [show 2*1=(1:ℕ)+1 by decide,sum_range_succ,sum_range_one]
    exact hp 0 (by decide) (by decide)
  | succ s hs ih =>
    rw [show 2*(s+1)=2*s+1+1 by omega,sum_range_succ,sum_range_succ,add_assoc]
    exact add_pos (ih (fun i hi hi' => hp i hi (by omega)))
      (hp (2*s) (by rw [Nat.even_iff];omega) (by omega))

theorem rows79 (u m r : ℕ) (x y : ℤ)
    (hr : 2≤r) (he : Even r) (hru : r<u)
    (hx : ((u*m+r-1:ℕ):ℤ)<x) (hy : 0<y) :
    0 < ∑ j ∈ range (m+1), ∑ i ∈ range r,
      coeff79 (u*m+r-1) ((range (u*m+r)).filter (fun k => r ≤ k%u)) (u*j+i) *
        x^i * y^(m-j) := by
  refine sum_pos ?_ (nonempty_range_iff.mpr (by omega))
  intro j hj
  have hj' : j≤m := by have := mem_range.mp hj; omega
  rw [←sum_mul]
  apply mul_pos _ (by positivity)
  apply evenSum79 _ _ hr he
  intro i hi hir
  let k := u*j+i
  let K := u*m+r-1
  let P := fun a : ℕ => r ≤ a%u
  let A := (range (u*m+r)).filter P
  have hk : k+1≤K := by
    unfold K k
    have := Nat.mul_le_mul_left u hj'
    omega
  have hk0 : ¬P k := by
    unfold P k
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    omega
  have hk1 : ¬P (k+1) := by
    unfold P k
    rw [Nat.add_assoc,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    omega
  have H := coeffRatio79 k K P hk0 hk1 hk
  rw [show K+1=u*m+r by unfold K;omega] at H
  have hodd : Odd (i+1) := by
    apply Nat.odd_iff.mpr
    have := Nat.even_iff.mp hi
    omega
  have hright : 0<coeff79 K A (k+1) := by
    unfold k
    rw [Nat.add_assoc]
    exact coeffOdd79 u m r j (i+1) he hru hj' hir hodd
  change |coeff79 K A k| ≤ ((k:ℤ)+1)*|coeff79 K A (k+1)| at H
  rw [abs_of_pos hright] at H
  have hpx : (k:ℤ)+1<x := by change (K:ℤ)<x at hx; omega
  have hp : -coeff79 K A k < x * coeff79 K A (k+1) :=
    (neg_le_abs _).trans_lt (H.trans_lt (mul_lt_mul_of_pos_right hpx hright))
  have hx0 : 0<x := by omega
  rw [←Nat.add_assoc (u*j) i 1]
  change 0<coeff79 K A k*x^i+coeff79 K A (k+1)*x^(i+1)
  rw [pow_succ]
  linarith only [mul_lt_mul_of_pos_right hp (show 0<x^i by positivity)]

end Stage79
#print axioms Stage79.coeffRatio79
#print axioms Stage79.coeffOdd79
#print axioms Stage79.rows79
