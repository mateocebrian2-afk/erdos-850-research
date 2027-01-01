import Coeff79

namespace Stage79
open Finset
set_option maxHeartbeats 1500000

variable {R : Type*} [CommRing R]

/- The shift s keeps the induction within one family of binomial sums
   after lowering the index of the differentiated monomials. -/
private def summand (K : ℕ) (A : Finset ℕ) (s z : R) (i : ℕ) : R :=
  (-1:R)^(K-i) * (K.choose i:R) * (∏ h ∈ A, ((i:R)+s-h)) * z^i

private def total (K : ℕ) (A : Finset ℕ) (s z : R) : R :=
  ∑ i ∈ range (K+1), summand K A s z i

private theorem next (K : ℕ) (A : Finset ℕ) (s z : R) (i : ℕ) :
    (↑(i+1:ℕ):R) * summand (K+1) A s z (i+1) =
      (K+1:R)*z*summand K A (s+1) z i := by
  have H : ((K+1).choose (i+1):R) * (i+1) = ((K:R)+1) * K.choose i := by
    simpa only [Nat.cast_mul,Nat.cast_succ] using
      congrArg (fun n : ℕ => (n:R)) (Nat.succ_mul_choose_eq K i).symm
  unfold summand
  rw [Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one, pow_succ,
    show (i:R)+1+s=i+(s+1) by ring]
  linear_combination
    ((-1:R)^(K-i)*(∏ h ∈ A, ((i:R)+(s+1)-h))*z^i*z)*H

/-- Inserting an index acts by z*d/dz + s-h. The resulting recurrence
    uses integer sums only, with no division by the prime or any factorial. -/
private theorem step (K h : ℕ) (A : Finset ℕ) (s z : R) (hh : h ∉ A) :
    total (K+1) (insert h A) s z =
      (K+1:R)*z*total K A (s+1) z + (s-h)*total (K+1) A s z := by
  have main (i : ℕ) :
      summand (K+1) (insert h A) s z i =
        i*summand (K+1) A s z i + (s-h)*summand (K+1) A s z i := by
    unfold summand
    rw [prod_insert hh]
    ring
  unfold total
  simp_rw [main]
  rw [sum_add_distrib, ← mul_sum]
  congr 1
  rw [sum_range_succ',Nat.cast_zero,zero_mul,add_zero,mul_sum]
  exact sum_congr rfl fun i _ => next K A s z i

private theorem totalDvd (K : ℕ) (A : Finset ℕ) (s z : R) :
    (z-1)^(K-A.card) ∣ total K A s z := by
  induction A using Finset.induction_on generalizing K s with
  | empty =>
      have H : total K ∅ s z = (z-1)^K := by
        unfold total
        rw [sub_eq_add_neg,add_pow]
        apply sum_congr rfl
        intro i _
        rw [summand,prod_empty]
        ring
      rw [H,card_empty,Nat.sub_zero]
  | @insert h A hh ih =>
      cases K with
      | zero => simp
      | succ K =>
          rw [step K h A s z hh,card_insert_of_notMem hh,Nat.add_sub_add_right]
          apply dvd_add
          · exact dvd_mul_of_dvd_right (ih K (s+1)) _
          · exact dvd_mul_of_dvd_right
              ((pow_dvd_pow _ (show K-A.card ≤ K+1-A.card by omega)).trans (ih (K+1) s)) _

open Polynomial

/-- Polynomial form of interpolation over the integers. -/
theorem polynomialMoments79 (K : ℕ) (A : Finset ℕ) :
    (X-C (1:ℤ))^(K-A.card) ∣
      ∑ k ∈ range (K+1), C (coeff79 K A k) * X^k := by
  simpa only [total,summand,coeff79,add_zero,map_mul,map_pow,map_prod,
    map_sub,map_neg,map_one,map_natCast] using totalDvd K A 0 (X : ℤ[X])

/-- Removing a common factor does not lower the order at 1.
    No coprimality with z−1 is required. -/
theorem normalizedMoments79 (K : ℕ) (A : Finset ℕ) (z g : ℤ) (f : ℕ → ℤ)
    (hg : g≠0) (hf : ∀ i ∈ range (K+1), coeff79 K A i = g*f i) :
    (z-1)^(K-A.card) ∣ ∑ k ∈ range (K+1), f k * z^k := by
  have H := polynomialMoments79 K A
  have E : ∑ k ∈ range (K+1), C (coeff79 K A k) * X^k =
      C g * (∑ k ∈ range (K+1), C (f k) * X^k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hf i hi,map_mul,mul_assoc]
  rw [E] at H
  have hn : ¬ (X-C (1:ℤ)) ∣ C g := by
    rw [dvd_iff_isRoot, IsRoot.def,eval_C]
    exact hg
  obtain ⟨Q,hQ⟩ := (prime_X_sub_C (1:ℤ)).pow_dvd_of_dvd_mul_left _ hn H
  refine ⟨Q.eval z, ?_⟩
  simpa only [eval_finset_sum,eval_mul,eval_C,eval_X,eval_pow,eval_sub] using
    congrArg (eval z) hQ

/-- Interpolation with arbitrary omitted indices. If A is a subset of
    {0,...,K}, this yields one less than the number of retained indices
    as the guaranteed order at 1. -/
theorem moments79 (K : ℕ) (A : Finset ℕ) (z : ℤ) :
    (z-1)^(K-A.card) ∣ ∑ k ∈ range (K+1), coeff79 K A k * z^k := by
  simpa only [total, summand, coeff79, add_zero] using totalDvd K A 0 z

end Stage79

#print axioms Stage79.polynomialMoments79
#print axioms Stage79.normalizedMoments79
#print axioms Stage79.moments79
