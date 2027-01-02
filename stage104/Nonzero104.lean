import Local103

/-! Classification of the vanishing case for the central relation.
The upper primes of the reduced center must divide its common gcd. -/
namespace Stage104
open Stage98
set_option maxHeartbeats 1300000

theorem vanishing104 {G d n : ℕ} (_hg : 0<G) (hd : 0<d) (hn : d<n)
    (hc : d.Coprime n) (hs : ∀ p : ℕ, p.Prime → p∣n → p∣G)
    (he : 3*n^2+6*d^2 = 8*n*d+G^2*d^4) : G=3 ∧ d=1 ∧ n=3 := by
  have hd3 : d∣3 := by
    apply (hc.pow_right 2).dvd_of_dvd_mul_right
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_right
      (dvd_pow_self d (by decide : 2≠0)) 6)).mp
    rw [he]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
  have heven : ¬2∣n := by
    intro ht
    have hu := hs 2 Nat.prime_two ht
    have hv : 4∣6*d^2 := by
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ht 2) 3)).mp
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hu 2) _)
    rcases (Nat.dvd_prime Nat.prime_three).mp hd3 with h|h <;> rw [h] at hv <;> revert hv <;> decide
  have hprime (p : ℕ) (hp : p.Prime) (hp' : p∣n) : p=3 := by
    have hg := hs p hp hp'
    have h6 : p∣6 := by
      apply ((hc.symm.of_dvd_left hp').pow_right 2).dvd_of_dvd_mul_right
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_right
        (hp'.trans (dvd_pow_self n (by decide : 2≠0))) 3)).mp
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp' _) _)
        (dvd_mul_of_dvd_left (hg.trans (dvd_pow_self G (by decide))) _)
    rcases hp.dvd_mul.mp (show p∣2*3 from h6) with hu|hu
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hu
      exact False.elim (heven hp')
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hu
  obtain ⟨k,hk,hkn⟩ := pureSupport98 (by omega : 1<n) hprime
  have h3 : 3∣n := by rw [hkn]; exact dvd_pow_self _ hk.ne'
  have hg3 := hs 3 Nat.prime_three h3
  have hd1 := hc.eq_one_of_dvd (hd3.trans h3)
  subst d
  simp only [one_pow,mul_one] at he
  have h1 : k=1 := by
    by_contra! h
    have h9 : 9∣n := by rw [hkn]; exact pow_dvd_pow 3 (by omega : 2≤k)
    have h9' : 9∣6 := by
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_right
        (pow_dvd_pow_of_dvd h3 2) 3)).mp
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_right h9 _) (pow_dvd_pow_of_dvd hg3 2)
    omega
  rw [h1,pow_one] at hkn
  subst n
  exact ⟨(Nat.pow_left_inj (by decide : 2≠0)).mp (by norm_num at he ⊢; omega),rfl,rfl⟩

theorem nonzero104 {G d n : ℕ} (hg : 0<G) (hd : 1<d) (hn : d<n)
    (hc : d.Coprime n) (hs : ∀ p : ℕ, p.Prime → p∣n → p∣G) :
    3*n^2+6*d^2 ≠ 8*n*d+G^2*d^4 := by
  intro he
  exact hd.ne ((vanishing104 hg (by omega) hn hc hs he).2.1.symm)
end Stage104
