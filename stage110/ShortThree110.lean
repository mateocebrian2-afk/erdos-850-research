import BlocksThree109
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2200000

theorem shortThree110 {A U m d : ℕ} (ha : 1<A) (hu : 1<U) (hd : 0<d) (he : A^m=U^d) :
    ∃ a u : ℕ, 0<a ∧ 0<u ∧ 2^a≤A ∧ 2^u≤U ∧ U^a=A^u := by
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (by omega : A≠1)
  have he' := congrArg (fun z : ℕ => z.factorization p) he
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he'
  have hm : 0<m := by
    by_contra! h
    rw [show m=0 by omega,pow_zero] at he
    have := Nat.one_lt_pow hd.ne' hu
    omega
  have hpu := hp.dvd_of_dvd_pow (show p∣U^d by rw [←he];exact dvd_pow hpa hm.ne')
  refine ⟨A.factorization p,U.factorization p, hp.factorization_pos_of_dvd (by omega : A≠0) hpa,
    hp.factorization_pos_of_dvd (by omega : U≠0) hpu,?_,?_,?_⟩
  · exact (Nat.pow_le_pow_left hp.two_le _).trans
      (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd A p))
  · exact (Nat.pow_le_pow_left hp.two_le _).trans
      (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd U p))
  apply (Nat.pow_left_inj hd.ne').mp
  rw [←pow_mul,mul_comm _ d,pow_mul,←he,←pow_mul,he', mul_comm d _,pow_mul]

theorem highThree110 {x X A C B M t m n d : ℕ}
    (hx : 0<X) (hb : 0<B) (ht : t+1=3*M) (he : 2*B+t=t*X^2+2)
    (ha : A*X+1=X*B+A) (hc : C*X+C=X*B+1)
    (hr : A^m*C^n=M^d) (hx0 : 0<x) (hdv : x∣X)
    (hs : ∀ p : ℕ, p.Prime → p∣x → 2*X.factorization p≤B.factorization p) :
    3*m ≡ 3*n [MOD x] := by
  suffices hh : ∀ i j : ℕ, 3*i≤3*j → (∀ p : ℕ, p.Prime → p∣x →
      3*i ≡ 3*j [MOD p^(X.factorization p)]) → 3*i ≡ 3*j [MOD x] by
    have h (p : ℕ) (hp : p.Prime) (hpx : p∣x) :=
      centralExponentThree108 hx hb hp (hs p hp hpx) ht he ha hc hr
    rcases le_total (3*m) (3*n) with hl|hl
    · exact hh _ _ hl h
    exact (hh _ _ hl (fun p hp hpx => (h p hp hpx).symm)).symm
  intro i j hij hp
  rcases hij.eq_or_lt with h|h
  · rw [h]
  apply (Nat.modEq_iff_dvd' hij).mpr
  apply (Nat.factorization_prime_le_iff_dvd hx0.ne' (by omega)).mp
  intro p hpr
  by_cases hpx : p∣x
  · have hh := (Nat.modEq_iff_dvd' hij).mp (hp p hpr hpx)
    exact ((Nat.factorization_le_iff_dvd hx0.ne' hx.ne').mpr hdv p).trans
      ((hpr.pow_dvd_iff_le_factorization (by omega : 3*j-3*i≠0)).mp hh)
  rw [Nat.factorization_eq_zero_of_not_dvd hpx]
  omega

end Stage110
