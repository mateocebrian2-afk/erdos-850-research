import Step106

/-! If two coprime integers are inverses modulo one less than their
product, neither one can have order at most three. -/
namespace Stage107
set_option maxHeartbeats 1600000

private theorem invertFixed107 {a b t h : ℕ} (ht : t+1 = a*b)
    (he : a^h ≡ 1 [MOD t]) : b^h ≡ 1 [MOD t] := by
  have hh : a*b ≡ 1 [MOD t] := by
    rw [←ht]
    simp
  have hm := hh.pow h
  rw [mul_pow,one_pow] at hm
  simpa only [one_mul] using ((he.mul_right (b^h)).symm.trans hm)

private theorem orderedFixed107 {a b t h : ℕ} (ha : 1<a)
    (hab : a<b) (hc : a.Coprime b) (ht : t+1=a*b)
    (hh : 0<h) (he : a^h ≡ 1 [MOD t]) : 4≤h := by
  by_contra! h4
  have ha2 := Nat.mul_lt_mul_of_pos_left hab (by omega : 0<a)
  have ht0 : 0<t := by nlinarith
  have hp : 1<a^h := Nat.one_lt_pow (by omega) ha
  have hm := (Nat.modEq_iff_dvd' hp.le).mp he.symm
  have hs : h=3 := by
    by_contra hn
    have := Nat.le_of_dvd (show 0<a^h-1 by omega) hm
    have := Nat.pow_le_pow_right (show 0<a by omega) (show h≤2 by omega)
    rw [pow_two] at this
    omega
  subst h
  obtain ⟨k,hk⟩ := hm
  have hk0 : 0<k := Nat.pos_of_mul_pos_left (a:=t) (by omega)
  have h3 : a^3=t*k+1 := by omega
  have hk' : k<a := by
    by_contra! hn
    have := Nat.mul_le_mul_right a (show a*a≤t by omega)
    nlinarith [Nat.mul_le_mul_left t hn]
  have h1 : a∣k-1 := by
    have heq : a*b*k=a^3+(k-1) := by
      rw [←ht,add_mul,one_mul]; omega
    apply (Nat.dvd_add_right (dvd_pow_self a (by decide : 3≠0))).mp
    rw [←heq]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hk1 : k=1 := by
    by_contra hn
    have := Nat.le_of_dvd (show 0<k-1 by omega) h1
    omega
  rw [hk1,mul_one] at h3
  have hb : b=a^2 := Nat.mul_left_cancel (show 0<a by omega) (by rw [←ht,←h3]; ring)
  have hdiv : a∣b := hb.symm ▸ dvd_pow_self a (by decide : 2≠0)
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_eq_left hdiv] at hc
  omega

theorem minPeriodFixed107 {a b t h : ℕ} (ha : 1<a) (hb : 1<b)
    (hc : a.Coprime b) (ht : t+1=a*b)
    (hh : 0<h) (he : a^h ≡ 1 [MOD t]) : 4≤h := by
  rcases lt_trichotomy a b with hl|heq|hr
  · exact orderedFixed107 ha hl hc ht hh he
  · subst b
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] at hc
    omega
  exact orderedFixed107 hb hr hc.symm (ht.trans (mul_comm a b)) hh (invertFixed107 ht he)

theorem commonPeriodFixed107 {a b t u v : ℕ} (ha : 1<a) (hb : 1<b)
    (hc : a.Coprime b) (ht : t+1=a*b) (hu : 0<u)
    (he : a^u ≡ 1 [MOD t]) (hf : b^v ≡ 1 [MOD t]) : 4≤u.gcd v := by
  apply minPeriodFixed107 ha hb hc ht (Nat.gcd_pos_of_pos_left _ hu)
  have h' := invertFixed107 (ht.trans (mul_comm a b)) hf
  have hp (n : ℕ) : 1≤a^n := Nat.one_le_pow n _ (by omega)
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (hp _),←Nat.pow_sub_one_gcd_pow_sub_one]
  exact Nat.dvd_gcd ((Nat.modEq_iff_dvd' (hp _)).mp he.symm)
    ((Nat.modEq_iff_dvd' (hp _)).mp h'.symm)

end Stage107
