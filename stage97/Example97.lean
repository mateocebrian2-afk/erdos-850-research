import Force97

/-! A two-position test with a genuinely nontrivial initial progression. -/
namespace Stage97
set_option maxHeartbeats 1500000

private theorem powers {p k l e : ℕ} (h : p^e ≡ 1 [MOD l]) :
    p^(k*e) ≡ 1 [MOD l] := by
  rw [mul_comm k,pow_mul]
  simpa only [one_pow] using h.pow k

theorem nine97 : Forced97 5831 714 1 (3^2) := by
  have hv : 6≤(5831+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  refine Forced97.lift (F:=714) (i:=1) (t:=1) .root (by decide) Nat.prime_three
    (by omega) ?_
  intro k hs hd
  have hu : k<6 := by
    by_contra! h
    exact (by decide : ¬3^6∣top97 714 (5831+1)) ((pow_dvd_pow 3 h).trans hd)
  by_contra! hn
  have hk : k=5 := by omega
  subst k
  obtain ⟨r,j,hr,hrj,hnj⟩ := hs.2 7 3 (by decide) (by decide)
  have hp := hrj.1
  have hd' : r∣2^3*3^6 := hrj.2.1
  rcases hp.dvd_mul.mp hd' with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
    subst r
    exact hnj (powers (by decide))
  exact hr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))

theorem cascade97 : Forced97 5831 714 1 104958 := by
  have h : Forced97 5831 714 1 2142 := Forced97.join .root nine97
  have hp : Nat.Prime 7 := by decide
  have hv : 3≤(5831+0:ℕ).factorization 7 :=
    (hp.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have ht : Forced97 5831 714 1 (7^3) := by
    refine Forced97.lift (F:=2142) (i:=0) (t:=1) h (by decide) hp hv ?_
    intro k hs hd
    have hu : k<3 := by
      by_contra! h'
      exact (by decide : ¬7^3∣top97 2142 (5831+0)) ((pow_dvd_pow 7 h').trans hd)
    have hk : 0<k := hs.1.2.2.2.1
    have hn : ¬7^(k*2) ≡ 1 [MOD 9] := by
      rcases (show k=1 ∨ k=2 by omega) with rfl|rfl <;> decide
    obtain ⟨r,j,hr,hrj,hnj⟩ := hs.2 9 2 (by decide) hn
    have hq := hrj.1
    have hd' : r∣7^3*17 := hrj.2.1
    rcases hq.dvd_mul.mp hd' with hh|hh
    · exact (hr ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hh))).elim
    have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 17)).mp hh
    subst r
    exact (hnj (powers (by decide))).elim
  exact Forced97.join h ht

theorem noPair5831 {x : ℕ} (hx : 0<x) (hxy : x<5831)
    (hs : ∀ i : ℕ, i≤1 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣5831+i)) : False := by
  have h (i p : ℕ) (hi : i≤1) (hp : p.Prime) (hd : p∣5831+i) : p∣5831-x := by
    rw [show 5831-x=5831+i-(x+i) by omega]
    exact Nat.dvd_sub hd ((hs i hi p hp).mpr hd)
  have hr : 714∣5831-x := by
    have h6 : 6∣5831-x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3)
      (h 1 2 (by decide) (by decide) (by decide)) (h 1 3 (by decide) (by decide) (by decide))
    have h119 : 119∣5831-x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 7 17)
      (h 0 7 (by decide) (by decide) (by decide)) (h 0 17 (by decide) (by decide) (by decide))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 6 119) h6 h119
  have hd := forcedDvd97 hx hxy hr (fun i hi p hp => (hs i hi p hp).mp) cascade97
  have := Nat.le_of_dvd (by omega : 0<5831-x) hd
  omega

end Stage97
