import MainOdd108

/-! An explicit rise in all three positions, with two over twice the
common threshold and no assumption on the number of primes. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 1800000

private theorem finiteOdd108 {a b : ℕ} (ha : 0<a) (hb : 0<b) (hs : same98 a b) :
    b∣a^(b+1) := by
  apply (Nat.factorization_le_iff_dvd hb.ne' (pow_ne_zero _ ha.ne')).mp
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hd : p∣b
    · have h := hp.factorization_pos_of_dvd ha.ne' ((hs p hp).mpr hd)
      exact (Nat.factorization_lt p hb.ne').le.trans
        ((Nat.le_succ b).trans (Nat.le_mul_of_pos_right _ h))
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    omega
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  omega

theorem risesOdd108 {x y T K n : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=T*block95 x) (hT : T=K+2) (ho : ¬2∣T)
    (hc : (¬3∣K ∧ ¬freeSix107 (y/x) ((y+2)/(x+2)) (T+1) ((y+1)/(x+1)) K T)
      ∨ (∃ p a : ℕ, p.Prime ∧ 0<a ∧ K=p^a)) (hn : 2^(n+2)≤K) :
    (∃ p, rise106 x y 0 p (n+1)) ∧ (∃ p, rise106 x y 2 p (n+1)) ∧
    (∃ i p, (i=0 ∨ i=2) ∧ rise106 x y i p (2*n+1)) ∧
    (∃ p, rise106 x y 1 p (2*n+3)) := by
  obtain ⟨_,_,⟨w,Z,hw,hz,hcop⟩,hh⟩ := exceptionalOdd108 hx hxy hs hd ht hT ho hc
  obtain ⟨hpow,_,_,hu⟩ := hh n hn
  refine ⟨up106 hx hxy hs (by decide : 0≤2) ?_,up106 hx hxy hs (by decide : 2≤2) ?_,
    ?_,up106 hx hxy hs (by decide : 1≤2) ?_⟩
  · intro h
    exact (lt_irrefl n) (hu n (y+2) h (finiteOdd108 (by omega) (by omega) (hs 2 (by decide)))).1
  · intro h
    exact (lt_irrefl n) (hu y n (finiteOdd108 hx (by omega) (hs 0 (by decide))) h).2.1
  · by_cases h : y∣x^(2*n+1)
    · have hh' : ¬y+2∣(x+2)^(2*n+1) := by
        intro h'
        have := (hu _ _ h h').2.2
        nlinarith
      obtain ⟨p,hp⟩ := up106 hx hxy hs (by decide : 2≤2) hh'
      exact ⟨2,p,Or.inr rfl,hp⟩
    obtain ⟨p,hp⟩ := up106 hx hxy hs (by decide : 0≤2) h
    exact ⟨0,p,Or.inl rfl,hp⟩
  intro h
  obtain ⟨B,hb,hB,he,hpr⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)] at hpow
  have heq : 2*B+K=(K+2)*(x+1)^2 := by rw [hT] at he;omega
  have hcop' : B.Coprime Z := by
    apply Nat.coprime_of_dvd
    intro p hp hpb hpz
    have hpk : p∣K := by
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hpb 2)).mp
      rw [heq]
      exact dvd_mul_of_dvd_right (dvd_pow (hpr p hp hpb) (by decide)) _
    rw [hw] at hpk
    have := Nat.dvd_gcd (hp.dvd_of_dvd_pow hpk) hpz
    rw [hcop.gcd_eq_one] at this
    exact hp.not_dvd_one this
  have hdiv : B∣(x+1)^(2*(n+1)) := by
    apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0<x+1)
    rw [←hB,←pow_succ',show 2*(n+1)+1=2*n+3 by omega]
    exact h
  rw [hz,mul_pow,pow_mul,←hw] at hdiv
  exact (not_le_of_gt hpow) (Nat.le_of_dvd (pow_pos (by omega) _)
    ((hcop'.pow_right _).dvd_of_dvd_mul_right hdiv))

end Stage108
