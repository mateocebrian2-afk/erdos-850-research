import Den39
namespace Quintic850.N39
open Finset Nat
set_option maxHeartbeats 1000000

theorem prodModEq {M k : ℕ} (f g : ℕ → ℕ)
    (h : ∀ i<k, f i ≡ g i [MOD M]) :
    (∏ i ∈ range k, f i) ≡ (∏ i ∈ range k, g i) [MOD M] := by
  induction k with
  | zero => simpa only [range_zero,prod_empty] using (Nat.ModEq.refl (1:ℕ))
  | succ k ih =>
    rw [prod_range_succ,prod_range_succ]
    exact (ih (fun i hi => h i (by omega))).mul (h k (by omega))

/-- If the step is a unit modulo M, the M-part of k! divides every
    descending arithmetic progression of length k. The proof lifts the
    top to an ordinary natural descending factorial modulo M. -/
theorem progressionDivisible {m M A k : ℕ}
    (hm : 0<m) (hM : 1<M) (hcop : Nat.Coprime m M)
    (hA : ∀ i<k, m*i≤A) (hfact : M∣k.factorial) :
    M∣∏ i ∈ range k,(A-m*i) := by
  obtain ⟨x,hx⟩ := Nat.exists_mul_emod_eq_one_of_coprime hcop hM
  have Hx : m*x ≡ 1 [MOD M] := by
    change (m*x)%M=1%M
    rw [hx,Nat.mod_eq_of_lt hM]
  let t := x*A+M*k
  have ht : k≤t := by
    dsimp [t]
    have H := Nat.mul_le_mul_right k (show 1≤M by omega)
    simp only [one_mul] at H
    omega
  have H0 : m*(M*k) ≡ 0 [MOD M] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    use m*k
    ring
  have Ht : m*t ≡ A [MOD M] := by
    unfold t
    rw [mul_add,←mul_assoc m x A]
    simpa only [one_mul,add_zero] using (Hx.mul_right A).add H0
  have h (i : ℕ) (hi : i<k) : A-m*i ≡ m*(t-i) [MOD M] := by
    apply Nat.ModEq.add_right_cancel' (m*i)
    rw [Nat.sub_add_cancel (hA i hi),←mul_add,Nat.sub_add_cancel (by omega : i≤t)]
    exact Ht.symm
  have E := prodModEq (fun i => A-m*i) (fun i => m*(t-i)) h
  have H : M ∣ ∏ i ∈ range k,m*(t-i) := by
    rw [prod_mul_distrib,prod_const,card_range,←Nat.descFactorial_eq_prod_range]
    exact dvd_mul_of_dvd_right (dvd_trans hfact (Nat.factorial_dvd_descFactorial _ _)) _
  exact Nat.modEq_zero_iff_dvd.mp (E.trans (Nat.modEq_zero_iff_dvd.mpr H))

/-- The factor 5^(n+v_5(n!)) clears all generalized-binomial denominators.
    This proves existence of integer coefficients, not merely conditional
    consequences of an assumed integrality equation. -/
theorem integralDen (n k : ℕ) (hk : k≤n) (s : Bool) : den k ∣ D5 n*factor n k s := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hd
  letI : Fact p.Prime := ⟨hp⟩
  have hden : den k≠0 := by unfold den;positivity
  have Hval := (padicValNat_dvd_iff_le hden).mp hd
  by_cases h5 : p=5
  · subst p
    have d : padicValNat 5 (den k)=k+padicValNat 5 (k.factorial) := by
      unfold den
      rw [padicValNat.mul (by positivity : 5^k≠0) (Nat.factorial_ne_zero _),
        padicValNat.prime_pow]
    rw [d] at Hval
    have hf := factValMono hk
    have H : e≤n+padicValNat 5 (n.factorial) := by omega
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ H) _
  · have hp5 : ¬p∣5 := by
      intro h
      exact h5 ((Nat.prime_dvd_prime_iff_eq hp prime5).mp h)
    have d : padicValNat p (den k)=padicValNat p (k.factorial) := by
      unfold den
      rw [padicValNat.mul (by positivity : 5^k≠0) (Nat.factorial_ne_zero _),
        padicValNat.eq_zero_of_not_dvd (fun h => hp5 (hp.dvd_of_dvd_pow h)),zero_add]
    rw [d] at Hval
    by_cases hE : e=0
    · simp [hE]
    · have hM : 1<p^e := one_lt_pow₀ hp.one_lt hE
      have hcop := ((hp.coprime_iff_not_dvd.mpr hp5).symm).pow_right e
      have hfact := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).mpr Hval
      let A := if s then 5*n+1 else 5*n-1
      have hA (i : ℕ) (hi : i<k) : 5*i≤A := by cases s <;> dsimp [A] <;> omega
      have H := progressionDivisible (by decide : 0<5) hM hcop hA hfact
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left H ((2*n-k).choose n)) _

/-- Canonical integer-normalized coefficient (absolute sign convention).
    Its defining exact equation now follows without an integrality hypothesis. -/
def coeff (n : ℕ) (s : Bool) (k : ℕ) : ℕ := (D5 n * factor n k s)/den k

theorem coeffEquation {n k : ℕ} (hk : k≤n) (s : Bool) :
    den k*coeff n s k=D5 n*factor n k s := by
  unfold coeff
  exact Nat.mul_div_cancel' (integralDen n k hk s)

theorem largePrimeContent {p n : ℕ} (hp : p.Prime) (hp7 : 7≤p)
    (hn : 1≤n) (hB : 5*n+1<p*p) :
    (∀ s k, k≤n → p∣coeff n s k) ↔
      (rho5 p≤n%p ∧ p-rho5 p≤n%p) := by
  have hD : ¬p∣D5 n := by
    unfold D5
    intro h
    have H := hp.dvd_of_dvd_pow h
    have := Nat.le_of_dvd (by decide : 0<5) H
    omega
  exact commonIff hp hp7 hn hB hD (coeff n) (fun s k hk => coeffEquation hk s)

theorem strip5 {n : ℕ} (s : Bool) {R S : ℤ} (hR : (5:ℤ)∣R) :
    (5:ℤ)^n∣homogeneous n (coeff n s) R S :=
  cancel5 (coeff n s) s R S (fun k hk => coeffEquation hk s) hR

theorem strip25 {n : ℕ} (s : Bool) {R S : ℤ} (hR : (5:ℤ)^2∣R) :
    (D5 n:ℤ)∣homogeneous n (coeff n s) R S :=
  cancel5Squared (coeff n s) s R S (fun k hk => coeffEquation hk s) hR

end Quintic850.N39
#print axioms Quintic850.N39.progressionDivisible
#print axioms Quintic850.N39.integralDen
#print axioms Quintic850.N39.coeffEquation
#print axioms Quintic850.N39.largePrimeContent
#print axioms Quintic850.N39.strip5
#print axioms Quintic850.N39.strip25
