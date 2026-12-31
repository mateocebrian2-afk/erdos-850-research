import Content41
namespace Erdos850.N41
open Finset Nat Quintic850.N39 Erdos850.N40
set_option maxHeartbeats 1500000
theorem primeTopVal {m p n z : ℕ} (hm : m.Prime) (hp : p.Prime) (hne : p≠m) (hn : 1≤n)
    (hB : m*n+1<p*p) (hz : 0<z) (hzp : z<p) (hcong : m*z ≡ 1 [MOD p]) :
    padicValNat p (primeCoeff m n true n) = (if p-z≤n%p then 1 else 0) ∧
    padicValNat p (primeCoeff m n false n) = (if z≤n%p then 1 else 0) := by
  have C (s : Bool) := primeCoeffVal hm hp hne hn hB (le_rfl : n≤n) hz hzp hcong s
  have hc : carry p (n%p) (n%p)=0 := by simp [carry,not_le.mpr (Nat.mod_lt n hp.pos)]
  have I := indicesSeparate hp.pos (Nat.mod_lt n hp.pos) hz hzp
  constructor
  · simp only [C true,hc,zero_add,indexM,if_true,I.1]
  · simp only [C false,hc,zero_add,indexM,Bool.false_eq_true,if_false,I.2]

theorem primeValuationBound {m p n e j : ℕ} (hm : m.Prime) (hp : p.Prime) {R S : ℤ}
    (hS : S≠0) (hR : ¬(p:ℤ)∣R)
    (hc : ∀ s k, k≤n → p^e∣primeCoeff m n s k)
    (ha : (p:ℤ)^j∣homogeneous n (primeCoeff m n true) R S)
    (hb : (p:ℤ)^j∣homogeneous n (primeCoeff m n false) R S) :
    e+j ≤ padicValNat p (primeCoeff m n true n)+padicValNat p (primeCoeff m n false n) := by
  letI : Fact p.Prime := ⟨hp⟩
  have HC (s : Bool) (k : ℕ) (hk : k≤n) : (p:ℤ)^e∣(primeCoeff m n s k:ℤ) := by
    exact_mod_cast hc s k hk
  have hR0 : R≠0 := by intro H; exact hR (H ▸ dvd_zero _)
  have hR' : ¬p∣R.natAbs := by
    intro H
    exact hR (Int.dvd_natAbs.mp (by exact_mod_cast H))
  have h1 := primeHomGcdBound hm (d:=(p:ℤ)^e) (g:=(p:ℤ)^j) (T:=R+S) hS HC
    (by simpa using ha) (by simpa using hb)
  rw [add_sub_cancel_right,←pow_add] at h1
  have h2 := Int.natAbs_dvd_natAbs.mpr h1
  rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_pow] at h2
  have hprod : primeCoeff m n true n * primeCoeff m n false n * R.natAbs^(2*n)≠0 :=
    mul_ne_zero (mul_ne_zero (primeCoeffNe hm le_rfl true) (primeCoeffNe hm le_rfl false))
      (pow_ne_zero _ (by simpa using hR0))
  have H := (padicValNat_dvd_iff_le hprod).mp h2
  rw [padicValNat.mul (mul_ne_zero (primeCoeffNe hm le_rfl true) (primeCoeffNe hm le_rfl false))
      (pow_ne_zero _ (by simpa using hR0)),
    padicValNat.mul (primeCoeffNe hm le_rfl true) (primeCoeffNe hm le_rfl false)] at H
  have hZ : padicValNat p (R.natAbs^(2*n))=0 :=
    padicValNat.eq_zero_of_not_dvd (fun hd => hR' (hp.dvd_of_dvd_pow hd))
  omega

/-- Primes above sqrt(mn+1), other than primes dividing R, can contribute
    at most once to the actual evaluated pair gcd, and only if at least
    one of the two top coefficients has a p-factor. -/
theorem primeLargeEvalCap {m p n j z : ℕ} (hm : m.Prime) (hp : p.Prime) (hne : p≠m) (hn : 1≤n)
    (hB : m*n+1<p*p) (hz : 0<z) (hzp : z<p) (hcong : m*z ≡ 1 [MOD p]) {R S : ℤ} (hS : S≠0) (hR : ¬(p:ℤ)∣R)
    (ha : (p:ℤ)^j∣homogeneous n (primeCoeff m n true) R S)
    (hb : (p:ℤ)^j∣homogeneous n (primeCoeff m n false) R S) :
    j≤(if (z≤n%p ∨ p-z≤n%p) then 1 else 0) := by
  obtain ⟨hpv,hmv⟩ := primeTopVal hm hp hne hn hB hz hzp hcong
  by_cases H : z≤n%p ∧ p-z≤n%p
  · have C := (primeCommonIff hm hp hne hn hB hz hzp hcong).mpr H
    have E := primeValuationBound (e:=1) hm hp hS hR
      (fun s k hk => by simpa using C s k hk) ha hb
    simp [hpv,hmv,H.1,H.2] at E ⊢
    omega
  · have E := primeValuationBound (e:=0) hm hp hS hR
      (fun s k hk => by simp) ha hb
    rw [hpv,hmv] at E
    by_cases h1 : z≤n%p <;> by_cases h2 : p-z≤n%p <;> simp [h1,h2] at H E ⊢ <;> omega

end Erdos850.N41
#print axioms Erdos850.N41.primeTopVal
#print axioms Erdos850.N41.primeValuationBound
#print axioms Erdos850.N41.primeLargeEvalCap
