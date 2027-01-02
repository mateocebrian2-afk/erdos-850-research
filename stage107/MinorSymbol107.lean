import Five107
import Center107

/-! A rank-six criterion for both parities. Any dependence forces the
central valuation ratios at all primes of K except 3 to coincide. -/
namespace Stage107
open Stage98 Stage95 Stage106
set_option maxHeartbeats 2200000

private theorem minorCancelSymbol107 {b c d e i j r s : ℕ}
    (h1 : i*b+j*c=r*b+s*c) (h2 : i*d+j*e=r*d+s*e)
    (h3 : b*e≠d*c) : i=r := by
  have hh : i*(b*e)+r*(d*c)=r*(b*e)+i*(d*c) := by
    linarith only [congrArg (· * e) h1,congrArg (· * c) h2]
  rcases lt_or_gt_of_ne h3 with hl|hl
  · apply Nat.eq_of_mul_eq_mul_right (show 0<d*c-b*e by omega)
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  apply Nat.eq_of_mul_eq_mul_right (show 0<b*e-d*c by omega)
  rw [Nat.mul_sub,Nat.mul_sub]
  omega

private theorem minorRowSymbol107 {A C E B K J i j k l m n p : ℕ}
    (ha : 0<A) (hc : 0<C) (he : 0<E) (hb : 0<B) (hk : 0<K) (hj : 0<J)
    (hsA : ∀ p : ℕ, p.Prime → p∣A → p∣E)
    (hsC : ∀ p : ℕ, p.Prime → p∣C → p∣E)
    (hKJ : K.Coprime J)
    (hp : p.Prime) (hpk : p∣K) (hpe : ¬p∣E) :
    (A^i*C^j*E^k*B^l*K^m*J^n).factorization p=l*B.factorization p+m*K.factorization p := by
  have hpa : ¬p∣A := fun hd => hpe (hsA p hp hd)
  have hpc : ¬p∣C := fun hd => hpe (hsC p hp hd)
  have hpj : ¬p∣J := by
    intro hd
    have := Nat.dvd_gcd hpk hd
    rw [hKJ.gcd_eq_one] at this
    exact hp.not_dvd_one this
  simp only [Nat.factorization_mul (by positivity : A^i*C^j*E^k*B^l*K^m≠0) (by positivity : J^n≠0),
    Nat.factorization_mul (by positivity : A^i*C^j*E^k*B^l≠0) (by positivity : K^m≠0),
    Nat.factorization_mul (by positivity : A^i*C^j*E^k≠0) (by positivity : B^l≠0),
    Nat.factorization_mul (by positivity : A^i*C^j≠0) (by positivity : E^k≠0),
    Nat.factorization_mul (by positivity : A^i≠0) (by positivity : C^j≠0),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hpa,Nat.factorization_eq_zero_of_not_dvd hpc,
    Nat.factorization_eq_zero_of_not_dvd hpe,Nat.factorization_eq_zero_of_not_dvd hpj,
    mul_zero,zero_add,add_zero]

theorem minorSymbol107 {x y t K J p q i j k l m n r s u v w z : ℕ}
    (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hp : p.Prime) (hq : q.Prime) (hpk : p∣K) (hqk : q∣K) (hp3 : p≠3) (hq3 : q≠3)
    (hdet : ((y+1)/(x+1)).factorization p*K.factorization q ≠
      ((y+1)/(x+1)).factorization q*K.factorization p)
    (h : (y/x)^i*((y+2)/(x+2))^j*(t+1)^k*((y+1)/(x+1))^l*K^m*J^n =
      (y/x)^r*((y+2)/(x+2))^s*(t+1)^u*((y+1)/(x+1))^v*K^w*J^z) :
    i=r ∧ j=s ∧ k=u ∧ l=v ∧ m=w ∧ n=z := by
  have hm := (denominator106 hx hxy).mp hd
  obtain ⟨A,C,hA,hC,_,ha,hc,_,_,hsA,hsC⟩ := rowsSymbol107 hx hxy hs hm ht
  obtain ⟨B,hB,hb,_,_⟩ := central107 hx hxy hs hm ht
  have ha' : y/x=A := by rw [ha,Nat.mul_div_cancel_left _ hx]
  have hc' : (y+2)/(x+2)=C := by rw [hc,Nat.mul_div_cancel_left _ (by omega : 0<x+2)]
  have hb' : (y+1)/(x+1)=B := by rw [hb,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  obtain ⟨hJ,_,hKJ,_⟩ := privatePrime107 hx hxy hs hd ht hred
  have hK : 0<K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  rw [ha',hc',hb'] at h
  rw [hb'] at hdet
  have hv (a : ℕ) (hpr : a.Prime) (hak : a∣K) (hne : a≠3) :
      l*B.factorization a+m*K.factorization a=v*B.factorization a+w*K.factorization a := by
    have hae : ¬a∣t+1 := by
      intro hh
      apply hne
      apply (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp
      rcases hred with ⟨_,_⟩|⟨_,_,_⟩
      · rw [show t+1=2*K+3 by omega] at hh
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hak 2)).mp hh
      rw [show t+1=K+3 by omega] at hh
      exact (Nat.dvd_add_right hak).mp hh
    have hh := congrArg (fun d : ℕ => d.factorization a) h
    have hrow := fun i j k l m n =>
      minorRowSymbol107 (A:=A) (C:=C) (B:=B) (i:=i) (j:=j) (k:=k) (l:=l) (m:=m) (n:=n)
        (by omega) (by omega) (by omega) (by omega) hK (by omega)
        (fun p hp hd => (hsA p hp hd).2) (fun p hp hd => (hsC p hp hd).2) hKJ hpr hak hae
    exact (hrow i j k l m n).symm.trans (hh.trans (hrow r s u v w z))
  have hl := minorCancelSymbol107 (hv p hp hpk hp3) (hv q hq hqk hq3) hdet
  subst v
  have hh : A^i*C^j*(t+1)^k*K^m*J^n=A^r*C^s*(t+1)^u*K^w*J^z := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<B^l by positivity)
    rw [mul_right_comm _ (J^n), mul_right_comm _ (K^m),
      mul_right_comm _ (J^z), mul_right_comm _ (K^w)]
    exact h
  rw [←ha',←hc'] at hh
  obtain ⟨h1,h2,h3,h4,h5⟩ := five107 hx hxy hs hd ht hred hh
  exact ⟨h1,h2,h3,rfl,h4,h5⟩

end Stage107

