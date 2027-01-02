import Fixed109

/-! A rank relation controls the entire primary part at each increasing prime. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2300000

theorem strict110 {A C E M f m n d p : ℕ} (hA : M<A) (hC : 0<C) (hM : 0<M)
    (hac : A.Coprime C) (hE : E=3^f*M) (hd : 0<d) (he : A^m*C^n=M^d)
    (hp : p.Prime) (hpA : p∣A) (hp3 : p≠3) :
    E.factorization p<A.factorization p := by
  have ha : 0<A := by omega
  have hmd : m<d := by
    by_contra! h
    have hh := Nat.pow_lt_pow_left hA hd.ne'
    have hle := Nat.pow_le_pow_right ha h
    rw [←he] at hh
    exact (not_lt_of_ge (hle.trans (Nat.le_mul_of_pos_right _ (by positivity)))) hh
  have hpc : ¬p∣C := by
    intro h
    have hh := Nat.dvd_gcd hpA h
    rw [hac.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have hpa := hp.factorization_pos_of_dvd ha.ne' hpA
  have hh := congrArg (fun z : ℕ => z.factorization p) he
  dsimp only at hh
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_pow,
    Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd hpc,mul_zero,add_zero] at hh
  have h3 : ¬p∣3^f := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    (hp.dvd_of_dvd_pow h))
  rw [hE,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h3,zero_add]
  apply Nat.lt_of_mul_lt_mul_left (a:=d)
  rw [←hh]
  exact Nat.mul_lt_mul_of_pos_right hmd hpa

theorem primary110 {A E p R k : ℕ} (hp : p.Prime) (ha : 0<A) (he : 0<E)
    (hlt : E.factorization p<A.factorization p)
    (heq : 2*A=2*E+R) (hr : p^k∣R) : p^k∣2*E := by
  have hval : (2*E).factorization p<(2*A).factorization p := by
    rw [Nat.factorization_mul (by decide) he.ne',Nat.factorization_mul (by decide) ha.ne',
      Finsupp.add_apply,Finsupp.add_apply]
    omega
  by_contra h
  have hk := mt (hp.pow_dvd_iff_le_factorization (by positivity : 2*E≠0)).mpr h
  have hdiv := (hp.pow_dvd_iff_le_factorization (by positivity : 2*A≠0)).mpr
    (Nat.succ_le_of_lt hval)
  rw [heq] at hdiv
  have hd := (Nat.dvd_add_left ((pow_dvd_pow p (show (2*E).factorization p+1≤k by omega)).trans hr)).mp hdiv
  have := (hp.pow_dvd_iff_le_factorization (by positivity : 2*E≠0)).mp hd
  omega

theorem retained110 {a A E r : ℕ} (ha : 0<a) (hA : 0<A) (he : 0<E)
    (heq : 2*A=2*E+a*r)
    (hval : ∀ p : ℕ, p.Prime → p∣A → E.factorization p<A.factorization p) :
    (a/a.gcd (2*E)).Coprime A := by
  have hg := Nat.gcd_pos_of_pos_left (2*E) ha
  have he' := Nat.mul_div_cancel' (Nat.gcd_dvd_left a (2*E))
  have hr : 0<a/a.gcd (2*E) := Nat.pos_of_mul_pos_left (a:=a.gcd (2*E)) (by omega)
  apply Nat.coprime_of_dvd
  intro p hp hpf hpa
  have hpos := hp.factorization_pos_of_dvd hr.ne' hpf
  have hv := congrArg (fun z : ℕ => z.factorization p) he'
  dsimp only at hv
  rw [Nat.factorization_mul hg.ne' hr.ne',Finsupp.add_apply] at hv
  have hpow := (hp.pow_dvd_iff_le_factorization ha.ne').mpr (le_refl (a.factorization p))
  have hd := primary110 hp hA he (hval p hp hpa) heq (dvd_mul_of_dvd_left hpow r)
  have := (hp.pow_dvd_iff_le_factorization hg.ne').mp (Nat.dvd_gcd hpow hd)
  omega
end Stage110
