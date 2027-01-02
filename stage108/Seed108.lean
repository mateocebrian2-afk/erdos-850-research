import Start108

/-! The two blocks supply both the initial divisibility and the
conditional divisibilities at all subsequent orders. -/
namespace Stage108
set_option maxHeartbeats 2400000

private theorem ten108 {U V M : ℕ} (hU : 1<U) (hV : 1<V) (hc : U.Coprime V)
    (hM : M=U*V) (h3 : M%3=1) : 10≤M := by
  by_contra! h
  have h1 : U≤4 := by nlinarith
  have h2 : V≤4 := by nlinarith
  subst M
  interval_cases U <;> interval_cases V <;> first | omega | exact (by decide : ¬Nat.Coprime 2 2) hc

theorem seed108 {x A C M : ℕ} (hx : 6≤x) (hx3 : 3∣x+1) (h3 : M%3=1)
    (ha : 1<A) (hc : 1<C) (hcop : A.Coprime C)
    (hs : ∀ p : ℕ, p.Prime → p∣A → p∣x ∧ p∣M)
    (hs' : ∀ p : ℕ, p.Prime → p∣C → p∣x+2 ∧ p∣M)
    (hea : 2*A=2+(3*M-1)*(x+1)*(x+2)) (hec : 2*C=2+(3*M-1)*x*(x+1))
    (hr : ∃ m n d : ℕ, 0<d ∧ A^m*C^n=M^d) :
    10≤M ∧ M∣x*(x+2) ∧ M^3∣A*C ∧ (∀ k : ℕ, M^k≤2^k*C → M^k∣A*C) ∧
    12*M+40*M^2+2*M^3≤3*(x*(x+2)) := by
  obtain ⟨m,n,d,hd,he⟩ := hr
  obtain ⟨U,V,hu,hv,hm,hu',hv',_,_,hh⟩ := blocks108 ha hc hcop
    (fun p hp h => (hs p hp h).2) (fun p hp h => (hs' p hp h).2) hd he
  have huv : U.Coprime V := by
    apply Nat.coprime_of_dvd
    intro p hp hpu hpv
    have hpa : p∣A := hp.dvd_of_dvd_pow (show p∣A^m by rw [hu'];exact dvd_pow hpu hd.ne')
    have hpc : p∣C := hp.dvd_of_dvd_pow (show p∣C^n by rw [hv'];exact dvd_pow hpv hd.ne')
    have := Nat.dvd_gcd hpa hpc
    rw [hcop.gcd_eq_one] at this
    exact hp.not_dvd_one this
  have hm10 := ten108 hu hv huv hm h3
  have hA : C≤A := by linarith only [hea,hec,show 0≤(3*M-1)*(x+1) by positivity]
  have hb (k : ℕ) (h : M^k≤2^k*C) : M^k∣A*C :=
    hh _ (h.trans (Nat.mul_le_mul_left _ hA)) h
  have hC : M*(x*(x+2))<C := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hx
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm10
    rw [show 3*(10+j)-1=29+3*j by omega] at hec
    linarith only [hec,show 0 ≤ i by omega,show 0 ≤ j by omega,show 0 ≤ i*j by positivity,
      show 0 ≤ i^2 by positivity,show 0 ≤ j*i^2 by positivity]
  have hZ : 3≤x*(x+2) := by nlinarith
  have heq := equationThree108 (by omega : 1≤M) hea hec
  have h1 : M∣A*C := by
    simpa only [pow_one] using hb 1 (by rw [pow_one,pow_one];nlinarith)
  have hz : M∣x*(x+2) := by
    apply firstLift108 (by omega) h3 hZ _ heq h1
    intro p hp hpm
    have hpd : p∣A^m*C^n := by rw [he];exact dvd_pow hpm hd.ne'
    rcases hp.dvd_mul.mp hpd with h|h
    · exact dvd_mul_of_dvd_left (hs p hp (hp.dvd_of_dvd_pow h)).1 _
    exact dvd_mul_of_dvd_right (hs' p hp (hp.dvd_of_dvd_pow h)).1 _
  have h2 : M^2∣A*C := hb 2 (by nlinarith [Nat.le_of_dvd (by omega) hz])
  have hZ' : 3∣x*(x+2)+1 := by rw [show x*(x+2)+1=(x+1)^2 by ring];exact dvd_pow hx3 (by decide)
  have hlt := secondLift108 (by omega) h3 hz hZ' heq h2
  have h3' : M^3∣A*C := hb 3 (by nlinarith [Nat.mul_lt_mul_of_pos_left hlt (by omega : 0<M)])
  exact ⟨hm10,hz,h3',hb,allHeightThree108 hm10 h3 hx hx3 hz hea hec h3' (fun h => hb _ h.le)⟩
end Stage108
