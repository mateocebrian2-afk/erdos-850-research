import GenWronskian41
namespace Erdos850.N41
open Finset Nat Cubic850.N38 Quintic850.N39 Erdos850.N40
set_option maxHeartbeats 1500000
def indexM (p n z : ℕ) (s : Bool) : ℕ :=
  if s then plusIndex p (n%p) z else minusIndex p (n%p) z

theorem indexSpecM {m p n z : ℕ} (hp : p.Prime) (hm : 2≤m) (hn : 1≤n) (hz : 0<z) (hzp : z<p) (H : m*z ≡ 1 [MOD p]) (s : Bool) :
    indexM p n z s<p ∧
      (m*indexM p n z s ≡ (if s then m*n+1 else m*n-1) [MOD p]) := by
  have E := (Nat.mod_modEq n p).mul_left m
  cases s
  · simp only [indexM,Bool.false_eq_true,if_false,minusIndex]
    refine ⟨Nat.mod_lt _ hp.pos,?_⟩
    apply ((Nat.mod_modEq _ p).mul_left m).trans
    have H0 : m*p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    have H1 : m*(n%p+p) ≡ m*n [MOD p] := by
      rw [mul_add]
      simpa using E.add H0
    have H2 : m*(n%p+p-z)+m*z ≡ (m*n-1)+1 [MOD p] := by
      rw [←mul_add,show n%p+p-z+z=n%p+p by omega,
        show m*n-1+1=m*n by have := Nat.mul_pos (by omega : 0<m) (by omega : 0<n); omega]
      exact H1
    exact H.add_right_cancel H2
  · simp only [indexM,if_true,plusIndex]
    refine ⟨Nat.mod_lt _ hp.pos,?_⟩
    apply ((Nat.mod_modEq _ p).mul_left m).trans
    rw [mul_add]
    exact E.add H

theorem primeCoeffVal {m p n k z : ℕ} (hm : m.Prime) (hp : p.Prime) (hne : p≠m) (hn : 1≤n)
    (hB : m*n+1<p*p) (hk : k≤n) (hz : 0<z) (hzp : z<p)
    (hcong : m*z ≡ 1 [MOD p]) (s : Bool) :
    padicValNat p (primeCoeff m n s k)=
      carry p (n%p) (k%p)+(if indexM p n z s<k%p then 1 else 0) := by
  letI : Fact p.Prime := ⟨hp⟩
  have he := primeEquation hm hk s
  have hD : ¬p∣primeD m n := by
    intro H
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hm).mp (hp.dvd_of_dvd_pow H))
  have hm2 := hm.two_le
  have h2n : 2*n<p*p := (Nat.mul_le_mul_right n hm2).trans_lt (by omega)
  have hD0 : primeD m n≠0 := by intro h; exact hD (h ▸ dvd_zero p)
  have hc : primeCoeff m n s k≠0 := by
    intro h; rw [h,mul_zero] at he
    exact mul_ne_zero hD0 (primeFactorNe hm hk s) he.symm
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hm).mp h))
  have hd : padicValNat p (primeDen m k)=k/p := by
    unfold primeDen
    rw [padicValNat.mul (by positivity : m^k≠0) (Nat.factorial_ne_zero _),
      padicValNat.eq_zero_of_not_dvd (fun h => (hp.coprime_iff_not_dvd.mp hcop) (hp.dvd_of_dvd_pow h)),
      zero_add,factVal hp (by omega)]
  have E := congrArg (padicValNat p) he
  rw [padicValNat.mul (by unfold primeDen;positivity : primeDen m k≠0) hc,hd,
    padicValNat.mul hD0 (primeFactorNe hm hk s),padicValNat.eq_zero_of_not_dvd hD,zero_add] at E
  obtain ⟨ht,H⟩ := indexSpecM hp hm2 hn hz hzp hcong s
  let A := if s then m*n+1 else m*n-1
  have hA (i : ℕ) (hi : i<k) : m*i<A := by
    have H := Nat.mul_le_mul_left m (show i+1≤n by omega)
    rw [Nat.mul_add,mul_one] at H
    cases s <;> dsimp [A] <;> omega
  have hA' : A<p*p := by cases s <;> dsimp [A] <;> omega
  have P := progressionVal hp hm.pos hcop hA hA' ht H
  have P0 : (∏ i ∈ range k, (A-m*i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact Nat.sub_ne_zero_of_lt (hA i (mem_range.mp hi))
  unfold primeFactor at E
  change k/p+padicValNat p (primeCoeff m n s k)=padicValNat p ((∏ i ∈ range k, (A-m*i))*(2*n-k).choose n) at E
  rw [padicValNat.mul P0 (Nat.choose_ne_zero (by omega)),P,
    chooseVal hp hk (by omega),subResidue hp.pos hk] at E
  unfold carry
  omega


theorem primeCommonIff {m p n z : ℕ} (hm : m.Prime) (hp : p.Prime) (hne : p≠m) (hn : 1≤n)
    (hB : m*n+1<p*p) (hz : 0<z) (hzp : z<p) (hcong : m*z ≡ 1 [MOD p]) :
    (∀ s k, k≤n → p∣primeCoeff m n s k) ↔
      (z≤n%p ∧ p-z≤n%p) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hr := Nat.mod_lt n hp.pos
  have hval (s k) (hk : k≤n) := primeCoeffVal hm hp hne hn hB hk hz hzp hcong s
  have C0 (s k) (hk : k≤n) : primeCoeff m n s k≠0 := primeCoeffNe hm hk s
  constructor
  · intro H
    have P := one_le_padicValNat_of_dvd (C0 true n le_rfl) (H true n le_rfl)
    have M := one_le_padicValNat_of_dvd (C0 false n le_rfl) (H false n le_rfl)
    rw [hval true n le_rfl] at P
    rw [hval false n le_rfl] at M
    have hc : carry p (n%p) (n%p)=0 := by simp [carry,not_le.mpr hr]
    rw [hc,zero_add] at P M
    simp only [indexM,if_true,Bool.false_eq_true,if_false] at P M
    have h₁ : plusIndex p (n%p) (z)<n%p := by by_contra h; simp [h] at P
    have h₂ : minusIndex p (n%p) (z)<n%p := by by_contra h; simp [h] at M
    exact (indicesSmall hp.pos hr hz hzp).mp ⟨h₁,h₂⟩
  · intro H s k hk
    have I := (localCriterion hp.pos hr hz hzp).mpr H (k%p) (Nat.mod_lt _ hp.pos)
    rw [← pow_one p]
    apply (padicValNat_dvd_iff_le (C0 s k hk)).mpr
    rw [hval s k hk]
    cases s
    · exact I.2
    · exact I.1

end Erdos850.N41
#print axioms Erdos850.N41.primeCoeffVal
#print axioms Erdos850.N41.primeCommonIff
