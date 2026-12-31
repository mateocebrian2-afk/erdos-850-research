import Exact39
namespace Quintic850.N39
open Finset Nat
set_option maxHeartbeats 1000000

def D5 (n : ℕ) : ℕ := 5^(n+padicValNat 5 (n.factorial))

theorem prime5 : Nat.Prime 5 := by decide

theorem factValMono {k n : ℕ} (hk : k≤n) :
    padicValNat 5 (k.factorial) ≤ padicValNat 5 (n.factorial) := by
  letI : Fact (Nat.Prime 5) := ⟨prime5⟩
  have H := Nat.factorial_dvd_factorial hk
  exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
    (dvd_trans pow_padicValNat_dvd H)

/-- Elementary bound sufficient to remove the entire 5-power normalization
    when the anchor difference has two factors of 5. -/
theorem factValBound (k : ℕ) : 4*padicValNat 5 (k.factorial)≤k := by
  letI : Fact (Nat.Prime 5) := ⟨prime5⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k=0
    · simp [h]
    · have hq : k/5<k := Nat.div_lt_self (by omega) (by decide)
      have H := ih (k/5) hq
      rw [← padicValNat_mul_div_factorial k,padicValNat_factorial_mul]
      omega

/-- Valuation lower bound for any integer coefficient scaled by D5. -/
theorem coefficient5 {n k C : ℕ} (hk : k≤n) (s : Bool)
    (he : den k*C=D5 n*factor n k s) :
    n+padicValNat 5 (n.factorial) ≤ k+padicValNat 5 (k.factorial)+padicValNat 5 C := by
  letI : Fact (Nat.Prime 5) := ⟨prime5⟩
  have hC : C≠0 := by
    intro h; rw [h,mul_zero] at he
    exact mul_ne_zero (show D5 n≠0 by unfold D5;positivity) (factorNe hk s) he.symm
  have H := congrArg (padicValNat 5) he
  rw [padicValNat.mul (show den k≠0 by unfold den;positivity) hC,
    padicValNat.mul (show D5 n≠0 by unfold D5;positivity) (factorNe hk s)] at H
  unfold den D5 at H
  rw [padicValNat.mul (by positivity : 5^k≠0) (Nat.factorial_ne_zero _),
    padicValNat.prime_pow,padicValNat.prime_pow] at H
  omega

def homogeneous (n : ℕ) (C : ℕ → ℕ) (R S : ℤ) : ℤ :=
  ∑ k ∈ range (n+1), (C k:ℤ)*R^k*S^(n-k)

/-- With v5(R)≥1 we may strip 5^n from the evaluated pair without
    losing any 2-adic accuracy. -/
theorem cancel5 {n : ℕ} (C : ℕ → ℕ) (s : Bool) (R S : ℤ)
    (he : ∀ k≤n, den k*C k=D5 n*factor n k s)
    (hR : (5:ℤ)∣R) :
    (5:ℤ)^n ∣ homogeneous n C R S := by
  letI : Fact (Nat.Prime 5) := ⟨prime5⟩
  unfold homogeneous
  apply Finset.dvd_sum
  intro k hk
  have hk' : k≤n := by have := mem_range.mp hk;omega
  have hV := coefficient5 hk' s (he k hk')
  have hF := factValMono hk'
  have hC : C k≠0 := by
    intro h; have H := he k hk'; rw [h,mul_zero] at H
    exact mul_ne_zero (show D5 n≠0 by unfold D5;positivity) (factorNe hk' s) H.symm
  have hpow : 5^(n-k) ∣ C k := (padicValNat_dvd_iff_le hC).mpr (by omega)
  have hc : (5:ℤ)^(n-k) ∣ (C k:ℤ) := by exact_mod_cast hpow
  have hr := pow_dvd_pow_of_dvd hR k
  have H := mul_dvd_mul hc hr
  rw [←pow_add,show n-k+k=n by omega] at H
  exact dvd_mul_of_dvd_left H _

/-- With v5(R)≥2 the full initial normalization D5 is removable. -/
theorem cancel5Squared {n : ℕ} (C : ℕ → ℕ) (s : Bool) (R S : ℤ)
    (he : ∀ k≤n, den k*C k=D5 n*factor n k s)
    (hR : (5:ℤ)^2∣R) :
    (D5 n:ℤ) ∣ homogeneous n C R S := by
  letI : Fact (Nat.Prime 5) := ⟨prime5⟩
  unfold homogeneous
  apply Finset.dvd_sum
  intro k hk
  have hk' : k≤n := by have := mem_range.mp hk;omega
  have hV := coefficient5 hk' s (he k hk')
  have hF := factValBound k
  have hC : C k≠0 := by
    intro h; have H := he k hk'; rw [h,mul_zero] at H
    exact mul_ne_zero (show D5 n≠0 by unfold D5;positivity) (factorNe hk' s) H.symm
  have hp : (5:ℤ)^padicValNat 5 (C k) ∣ (C k:ℤ) := by exact_mod_cast (pow_padicValNat_dvd (p:=5) (n:=C k))
  have hr := pow_dvd_pow_of_dvd hR k
  rw [←pow_mul] at hr
  have H := mul_dvd_mul hp hr
  rw [←pow_add] at H
  have hE : n+padicValNat 5 (n.factorial)≤padicValNat 5 (C k)+2*k := by omega
  have h0 := dvd_trans (pow_dvd_pow (5:ℤ) hE) H
  unfold D5
  push_cast
  exact dvd_mul_of_dvd_left h0 _

/-- In particular, division by a power of 5 preserves the full accuracy
    modulo 2^c when the divided integer is known exactly. -/
theorem cancelOddScale {z w : ℤ} {c v : ℕ} (h : z=(5:ℤ)^v*w)
    (hz : (2:ℤ)^c∣z) : (2:ℤ)^c∣w := by
  have H : IsCoprime (2:ℤ) 5 := ⟨-2,1,by norm_num⟩
  have H' : IsCoprime ((2:ℤ)^c) ((5:ℤ)^v) := (H.pow_left).pow_right
  rw [h,mul_comm] at hz
  exact H'.dvd_of_dvd_mul_right hz

end Quintic850.N39
#print axioms Quintic850.N39.factValBound
#print axioms Quintic850.N39.cancel5
#print axioms Quintic850.N39.cancel5Squared
#print axioms Quintic850.N39.cancelOddScale
