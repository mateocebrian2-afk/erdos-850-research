import Height91
import Best91
import Pair91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

private theorem localTight91 {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (H : ∀ p : ℕ, p.Prime → 4*y.factorization p ≤ 21*x.factorization p) :
    (upperPart90 x y)^21 ∣ y := by
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  apply (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mp
  unfold upperPart90
  rw [Nat.factorization_pow, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hy.ne' (by positivity), Nat.factorization_pow]
  intro p
  simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · have h := H p hp
    omega
  rw [Nat.factorization_eq_zero_of_not_prime y hp]
  simp

theorem charge21 {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hs : ∀ p : ℕ, p.Prime → (p∣x ↔ p∣y))
    (H : ∀ p : ℕ, p.Prime → p∣y → 4*y.factorization p < 21*x.factorization p)
    (p : ℕ) (hp : p.Prime) (hd : p∣upperPart90 x y) :
    (upperPart90 x y)^21 * p^5 ∣ y := by
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  have hdiv := localTight91 hx hy (fun q hq => by
    by_cases h : q ∣ x
    · exact (H q hq ((hs q hq).mp h)).le
    rw [Nat.factorization_eq_zero_of_not_dvd (mt (hs q hq).mpr h)]
    simp)
  have hp0 := hp.pos
  apply (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mp
  rw [Nat.factorization_mul (by positivity) (by positivity),hp.factorization_pow]
  intro q
  rw [Finsupp.add_apply]
  by_cases heq : q = p
  · subst q
    have hr := H p hp (hd.trans (upperDvd91 x y))
    have hv := hp.factorization_pos_of_dvd he.ne' hd
    rw [Finsupp.single_eq_same,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    unfold upperPart90 at hv ⊢
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hy.ne' (by positivity), Nat.factorization_pow] at hv ⊢
    simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul] at hv ⊢
    omega
  rw [Finsupp.single_eq_of_ne heq, add_zero]
  exact (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mpr hdiv q

/-- If every increase lies strictly below 21/4, one of the first
    fifteen primes occurs to high powers at a common position. -/
theorem smallPrime91 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i →
      4*(y+i).factorization p < 21*(x+i).factorization p) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p < 50 ∧ p^9 ∣ x+i ∧ p^47 ∣ y+i ∧
      26*(x+i).factorization p < 5*(y+i).factorization p ∧
      (y+1)*p^10 < 7573500^14 := by
  have hx0 : 0 < x := by omega
  have hy : 0 < y := by omega
  have h2 : 2 ∣ y → 2 ∣ x := (hs 0 (by decide) 2 Nat.prime_two).mpr
  obtain ⟨i,p,hi,hp,hpx,h⟩ := slope91 hx hxy hY hs
  have hpy := (hs i hi p hp).mp hpx
  have h' := H i hi p hp hpy
  have h9 : p^9 ∣ x+i := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have h47 : p^47 ∣ y+i := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have c := charge21 (by omega : 0 < x+i) (by omega : 0 < y+i)
    (hs i hi) (H i hi) p hp ((primeExcess91 hp (by omega) (by omega)).mpr (by omega))
  have D (j : ℕ) (hj : j ≤ 2) : (upperPart90 (x+j) (y+j))^21 ∣ y+j := by
    apply localTight91 (by omega) (by omega)
    intro q hq
    by_cases hq' : q ∣ y+j
    · exact (H j hj q hq hq').le
    rw [Nat.factorization_eq_zero_of_not_dvd hq']
    simp
  have hd : (excess90 x y)^21*p^5 ∣ y*(y+1)*(y+2) := by
    rw [excessProduct91 h2, mul_pow, mul_pow]
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · rw [mul_right_comm _ _ (p^5), mul_right_comm _ _ (p^5)]
      exact mul_dvd_mul (mul_dvd_mul c (D 1 (by decide))) (D 2 (by decide))
    · rw [mul_right_comm _ _ (p^5), mul_assoc _ _ (p^5)]
      exact mul_dvd_mul (mul_dvd_mul (D 0 (by decide)) c) (D 2 (by decide))
    · rw [mul_assoc _ _ (p^5)]
      exact mul_dvd_mul (mul_dvd_mul (D 0 (by decide)) (D 1 (by decide))) c

  obtain ⟨he,hc⟩ := common91 (x:=x) hy
  have hl := growth91 hx0 hY he hc h2
  have ht : (y+1)*p^10 < 7573500^14 := by
    have hu : (excess90 x y)^21*p^5 ≤ (y+1)^3 :=
      (Nat.le_of_dvd (by positivity) hd).trans (by nlinarith)
    have hB : y+1 < 7573500^2 * (excess90 x y)^6 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=y+1)
      calc
        (y+1)*(y+1) = (y+1)^2 := by rw [pow_two]
        _ < (7573500*(x+1)*(excess90 x y)^3)^2 :=
          Nat.pow_lt_pow_left hl (by decide)
        _ = (x+1)^2 * (7573500^2 * (excess90 x y)^6) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hY
    have hp0 := hp.pos
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le ((y+1)^6))
    calc
      (y+1)^6*((y+1)*p^10) = (y+1)^7*p^10 := by rw [←mul_assoc,pow_succ (y+1) 6]
      _ < (7573500^2 * (excess90 x y)^6)^7*p^10 :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hB (by decide)) (by positivity)
      _ = 7573500^14*((excess90 x y)^21*p^5)^2 := by
        simp only [mul_pow,←pow_mul,mul_assoc]
      _ ≤ 7573500^14*((y+1)^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
      _ = (y+1)^6*7573500^14 := by rw [←pow_mul,mul_comm]
  refine ⟨i,p,hi,hp,?_,h9,h47,h,ht⟩
  by_contra! h50
  have hl' : p^47 ≤ 2*(y+1) := (Nat.le_of_dvd (by omega) h47).trans (by omega)
  have hf : 50^57 < 2*7573500^14 := by
    calc
      50^57 ≤ p^57 := Nat.pow_le_pow_left h50 _
      _ = p^47*p^10 := pow_add p 47 10
      _ ≤ 2*(y+1)*p^10 := Nat.mul_le_mul_right _ hl'
      _ < _ := by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left ht (by decide)
  exact (by decide : ¬ (50:ℕ)^57 < 2*7573500^14) hf

end Stage91
#print axioms Stage91.smallPrime91
