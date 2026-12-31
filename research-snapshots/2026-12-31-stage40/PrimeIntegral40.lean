import Integral39
namespace Erdos850.N40
open Finset Nat Quintic850.N39
set_option maxHeartbeats 1500000

def primeD (p n : ℕ) : ℕ := p^(n+padicValNat p n.factorial)
def primeFactor (p n k : ℕ) (s : Bool) : ℕ :=
  (∏ i ∈ range k, ((if s then p*n+1 else p*n-1)-p*i))*(2*n-k).choose n
def primeDen (p k : ℕ) : ℕ := p^k*k.factorial

theorem primeFactorNe {p n k : ℕ} (hp : p.Prime) (hk : k≤n) (s : Bool) :
    primeFactor p n k s≠0 := by
  have hp2 := hp.two_le
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hi' : i<n := lt_of_lt_of_le (mem_range.mp hi) hk
    have h := Nat.mul_le_mul_left p (show i+1≤n by omega)
    rw [Nat.mul_add,mul_one] at h
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  · exact Nat.choose_ne_zero (by omega)

theorem primeIntegral {p : ℕ} (hp : p.Prime) (n k : ℕ) (hk : k≤n) (s : Bool) :
    primeDen p k ∣ primeD p n * primeFactor p n k s := by
  have hp0 := hp.pos
  have hp2 := hp.two_le
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q e hq hd
  letI : Fact q.Prime := ⟨hq⟩
  have hden : primeDen p k≠0 := by unfold primeDen; positivity
  have Hval := (padicValNat_dvd_iff_le hden).mp hd
  by_cases h : q=p
  · subst q
    have d : padicValNat p (primeDen p k)=k+padicValNat p k.factorial := by
      unfold primeDen
      rw [padicValNat.mul (by positivity : p^k≠0) (Nat.factorial_ne_zero _),padicValNat.prime_pow]
    rw [d] at Hval
    have hf := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mp
      (dvd_trans (pow_padicValNat_dvd (p:=p) (n:=k.factorial)) (Nat.factorial_dvd_factorial hk))
    unfold primeD
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : e≤n+padicValNat p n.factorial)) _
  · have hn : ¬q∣p := fun hd => h ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
    have d : padicValNat q (primeDen p k)=padicValNat q k.factorial := by
      unfold primeDen
      rw [padicValNat.mul (by positivity : p^k≠0) (Nat.factorial_ne_zero _),
        padicValNat.eq_zero_of_not_dvd (fun h => hn (hq.dvd_of_dvd_pow h)),zero_add]
    rw [d] at Hval
    by_cases hE : e=0
    · simp [hE]
    · have hM : 1<q^e := one_lt_pow₀ hq.one_lt hE
      have hcop := ((hq.coprime_iff_not_dvd.mpr hn).symm).pow_right e
      have hfact := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).mpr Hval
      let A := if s then p*n+1 else p*n-1
      have hA (i : ℕ) (hi : i<k) : p*i≤A := by
        have h := Nat.mul_le_mul_left p (show i+1≤n by omega)
        rw [Nat.mul_add,mul_one] at h
        cases s <;> dsimp [A] <;> omega
      have H := progressionDivisible hp.pos hM hcop hA hfact
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left H ((2*n-k).choose n)) _

def primeCoeff (p n : ℕ) (s : Bool) (k : ℕ) : ℕ := (primeD p n * primeFactor p n k s)/primeDen p k

theorem primeEquation {p n k : ℕ} (hp : p.Prime) (hk : k≤n) (s : Bool) :
    primeDen p k*primeCoeff p n s k=primeD p n*primeFactor p n k s := by
  unfold primeCoeff
  exact Nat.mul_div_cancel' (primeIntegral hp n k hk s)

theorem primeCoeffNe {p n k : ℕ} (hp : p.Prime) (hk : k≤n) (s : Bool) :
    primeCoeff p n s k≠0 := by
  have hp0 := hp.pos
  intro h; have H := primeEquation hp hk s; rw [h,mul_zero] at H
  exact mul_ne_zero (by unfold primeD;positivity) (primeFactorNe hp hk s) H.symm

theorem primeStrip {p n : ℕ} (hp : p.Prime) (s : Bool) {R S : ℤ} (hR : (p:ℤ)∣R) :
    (p:ℤ)^n∣homogeneous n (primeCoeff p n s) R S := by
  have hp0 := hp.pos
  letI : Fact p.Prime := ⟨hp⟩
  unfold homogeneous
  apply Finset.dvd_sum
  intro k hk
  have hk' : k≤n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have he := primeEquation hp hk' s
  have hC := primeCoeffNe hp hk' s
  have H := congrArg (padicValNat p) he
  rw [padicValNat.mul (by unfold primeDen;positivity) hC,
    padicValNat.mul (by unfold primeD;positivity) (primeFactorNe hp hk' s)] at H
  unfold primeDen primeD at H
  rw [padicValNat.mul (by positivity : p^k≠0) (Nat.factorial_ne_zero _),
    padicValNat.prime_pow,padicValNat.prime_pow] at H
  have hf := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mp
    (dvd_trans (pow_padicValNat_dvd (p:=p) (n:=k.factorial)) (Nat.factorial_dvd_factorial hk'))
  have hpow : p^(n-k)∣primeCoeff p n s k :=
    (padicValNat_dvd_iff_le hC).mpr (by omega)
  have hc : (p:ℤ)^(n-k)∣(primeCoeff p n s k:ℤ) := by exact_mod_cast hpow
  have J := mul_dvd_mul hc (pow_dvd_pow_of_dvd hR k)
  rw [←pow_add,show n-k+k=n by omega] at J
  exact dvd_mul_of_dvd_left J _

/-- Two powers of the prime in R allow the entire initial normalization
    to be canceled, for all prime exponents. -/
theorem primeStripFull {p n : ℕ} (hp : p.Prime) (s : Bool) {R S : ℤ} (hR : (p:ℤ)^2∣R) :
    (primeD p n:ℤ)∣homogeneous n (primeCoeff p n s) R S := by
  have hp0 := hp.pos
  have hp2 := hp.two_le
  letI : Fact p.Prime := ⟨hp⟩
  unfold homogeneous
  apply Finset.dvd_sum
  intro k hk
  have hk' : k≤n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have he := primeEquation hp hk' s
  have hC := primeCoeffNe hp hk' s
  have H := congrArg (padicValNat p) he
  rw [padicValNat.mul (by unfold primeDen;positivity) hC,
    padicValNat.mul (by unfold primeD;positivity) (primeFactorNe hp hk' s)] at H
  unfold primeDen primeD at H
  rw [padicValNat.mul (by positivity : p^k≠0) (Nat.factorial_ne_zero _),
    padicValNat.prime_pow,padicValNat.prime_pow] at H
  have hv := sub_one_mul_padicValNat_factorial (p:=p) k
  have hF : padicValNat p k.factorial≤k := by
    have H := Nat.mul_le_mul_right (padicValNat p k.factorial) (by omega : 1≤p-1)
    rw [one_mul,hv] at H
    omega
  have h1 : (p:ℤ)^padicValNat p (primeCoeff p n s k)∣(primeCoeff p n s k:ℤ) :=
    by exact_mod_cast (pow_padicValNat_dvd (p:=p) (n:=primeCoeff p n s k))
  have h2 := pow_dvd_pow_of_dvd hR k
  rw [←pow_mul] at h2
  have J := mul_dvd_mul h1 h2
  rw [←pow_add] at J
  have hE : n+padicValNat p n.factorial≤padicValNat p (primeCoeff p n s k)+2*k := by omega
  unfold primeD
  push_cast
  exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p:ℤ) hE) J) _

end Erdos850.N40
#print axioms Erdos850.N40.primeIntegral
#print axioms Erdos850.N40.primeEquation
#print axioms Erdos850.N40.primeStrip

#print axioms Erdos850.N40.primeStripFull
