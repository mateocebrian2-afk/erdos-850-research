import LocalHermite107

/-! A small-prime test for the possible vanishing of the left
second-order coefficient. -/
namespace Stage107
set_option maxHeartbeats 1700000

private theorem divisorBoundHermite107 {c : ℕ} (hc : 0<c)
    (h : ∀ p : ℕ, p.Prime → p∣c → p=2 ∨ p=5)
    (h2 : ¬16∣c) (h5 : ¬25∣c) : c≤40 := by
  apply Nat.le_of_dvd (by decide : 0<40)
  apply (Nat.factorization_le_iff_dvd hc.ne' (by decide)).mp
  intro p
  by_cases hd : c.factorization p=0
  · rw [hd]; exact Nat.zero_le _
  have hp := Nat.prime_of_mem_primeFactors
    (show p∈c.primeFactors by rw [←Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hd)
  rcases h p hp (Nat.dvd_of_factorization_pos hd) with rfl|rfl
  · have hh : c.factorization 2 < 4 :=
      lt_of_not_ge (fun hh => h2 ((hp.pow_dvd_iff_le_factorization hc.ne').mpr hh))
    exact (Nat.le_of_lt_succ hh).trans
      ((hp.pow_dvd_iff_le_factorization (by decide : 40≠0)).mp (by decide : 2^3∣40))
  have hh : c.factorization 5 < 2 :=
    lt_of_not_ge (fun hh => h5 ((hp.pow_dvd_iff_le_factorization hc.ne').mpr hh))
  exact (Nat.le_of_lt_succ hh).trans
    ((hp.pow_dvd_iff_le_factorization (by decide : 40≠0)).mp (by decide : 5^1∣40))

theorem boundHermite107 {a b k c w : ℕ} (hk : 0<k)
    (hs : ∀ p : ℕ, p.Prime → p∣b → p∣a)
    (h3 : ¬3∣a) (h4 : ¬4∣b) (hc : 40<c)
    (he : 8*b=a^k*c) (hw : w∣240)
    (hr : ∀ d : ℕ, d∣c → d∣a^2 → d∣5*a → d∣w) : False := by
  have hh : 240=2^4*3*5 := by decide
  have aux (p : ℕ) (hp : p.Prime) (hd : p∣c) (hn : p≠2) : p∣a := by
    have hu := dvd_mul_of_dvd_right hd (a^k)
    rw [←he] at hu
    apply hs p hp
    rcases hp.dvd_mul.mp hu with h|h
    · have hp' := hp.dvd_of_dvd_pow (show p∣2^3 from h)
      exact (hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp')).elim
    exact h
  have h2 : ¬16∣c := by
    intro ht
    have h2 := dvd_mul_of_dvd_right ht (a^k)
    rw [←he] at h2
    have h2' : 2∣b := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<8)
      (show 8*2∣8*b from h2)
    have h2'' := hs 2 Nat.prime_two h2'
    have h32 := mul_dvd_mul (h2''.trans (dvd_pow_self _ hk.ne')) ht
    rw [←he] at h32
    exact h4 (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<8)
      (show 8*4∣8*b from h32))
  have h5 : ¬25∣c := by
    intro ht
    have h5' := aux 5 (by decide) ((by decide : 5∣25).trans ht) (by decide)
    have h25 := (hr 25 ht (pow_dvd_pow_of_dvd h5' 2) (mul_dvd_mul (dvd_refl 5) h5')).trans hw
    exact (by decide : ¬25∣240) h25
  apply hc.not_ge
  apply divisorBoundHermite107 (by omega) _ h2 h5
  intro p hp hd
  by_cases h : p=2
  · exact Or.inl h
  have ha := aux p hp hd h
  have ht := (hr p hd (ha.trans (dvd_pow_self _ (by decide : 2≠0))) (dvd_mul_of_dvd_right ha 5)).trans hw
  rw [hh] at ht
  rcases hp.dvd_mul.mp ht with hv|hv
  · rcases hp.dvd_mul.mp hv with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    exact (h3 (this ▸ ha)).elim
  exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hv)
end Stage107
