import Ratio111

/-! The excess in the upper center is a power with a base dividing the
lower center. Its exponent is more than three times the matching exponent. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2300000

theorem power111 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let X := x+1
    let B := (y+1)/X
    let N := B/(B.gcd K)
    let H := X.gcd N
    ∃ R a b : ℕ, 1<R ∧ 0<a ∧ 3*a<b ∧ H=R^a ∧ N=R^b ∧
      H^2∣K ∧ (3∣N → ∀ p : ℕ, p.Prime → p∣N → p=3) ∧
      ∀ p : ℕ, p.Prime → p∣N → K.factorization p=2*X.factorization p ∧
        6*X.factorization p<(y+1).factorization p := by
  intro X B N H
  have hx0 : 0<X := by unfold X;omega
  have hb : 0<B := Nat.div_pos (by unfold X;omega) hx0
  have hN : 0<N := Nat.div_pos (Nat.gcd_le_left K hb) (Nat.gcd_pos_of_pos_left K hb)
  have hH : 0<H := Nat.gcd_pos_of_pos_left N hx0
  obtain ⟨hj,_,_,_⟩ := privatePrime107 hx hxy hs hd ht hred
  have hk : 0<K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  obtain ⟨q,hq,hqn,hgt,hr⟩ := ratio111 hx hxy hs hd ht hred hn
  change q∣N at hqn
  change 3*X.factorization q<N.factorization q at hgt
  have hqx := hq.factorization_pos_of_dvd hx0.ne' (hr q hq hqn).1
  have greater (p : ℕ) (hp : p.Prime) (hpn : p∣N) :
      3*X.factorization p<N.factorization p := by
    have h := Nat.mul_lt_mul_of_pos_right hgt (hp.factorization_pos_of_dvd hx0.ne' (hr p hp hpn).1)
    have hh : N.factorization p*X.factorization q=N.factorization q*X.factorization p :=
      (hr p hp hpn).2.2.2
    rw [←hh,mul_right_comm] at h
    exact Nat.lt_of_mul_lt_mul_right h
  have hv (p : ℕ) : H.factorization p=min (X.factorization p) (N.factorization p) := by
    rw [show H=X.gcd N from rfl,Nat.factorization_gcd hx0.ne' hN.ne',Finsupp.inf_apply]
  have hpw : H^(N.factorization q)=N^(X.factorization q) := by
    apply Nat.factorization_inj (pow_ne_zero _ hH.ne') (pow_ne_zero _ hN.ne')
    ext p
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul,hv]
    by_cases hp : p.Prime
    · by_cases hpn : p∣N
      · have := greater p hp hpn
        rw [min_eq_left (by omega),mul_comm (X.factorization q)]
        exact (hr p hp hpn).2.2.2.symm
      simp [Nat.factorization_eq_zero_of_not_dvd hpn]
    simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hH1 : 1<H := hq.one_lt.trans_le (Nat.le_of_dvd hH (Nat.dvd_gcd (hr q hq hqn).1 hqn))
  have hlt : H^3<N := by
    apply (Nat.pow_lt_pow_iff_left hqx.ne').mp
    rw [←hpw,←pow_mul]
    exact (Nat.pow_lt_pow_iff_right hH1).mpr hgt
  obtain ⟨R,a,b,hR,ha,_,heH,heN⟩ := common109 hH
    ((Nat.le_self_pow (by decide : 3≠0) H).trans_lt hlt) (by omega : 0<N.factorization q) hqx hpw
  have hab : 3*a<b := by
    rw [heH,heN,←pow_mul,mul_comm a] at hlt
    exact (Nat.pow_lt_pow_iff_right hR).mp hlt
  refine ⟨R,a,b,hR,ha,hab,heH,heN,?_,?_,?_⟩
  · apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hH.ne') hk.ne').mp
    intro p hp
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hv]
    by_cases hpn : p∣N
    · have h : K.factorization p=2*X.factorization p := (hr p hp hpn).2.1
      omega
    simp [Nat.factorization_eq_zero_of_not_dvd hpn]
  · intro hn3 p hp hpn
    exact (hr p hp hpn).2.2.1.mpr ((hr 3 Nat.prime_three hn3).2.2.1.mp rfl)
  · intro p hp hpn
    have hkp : K.factorization p=2*X.factorization p := (hr p hp hpn).2.1
    have hvn : N.factorization p=B.factorization p-K.factorization p := by
      unfold N
      rw [Nat.factorization_div (Nat.gcd_dvd_left B K),Finsupp.tsub_apply,
        Nat.factorization_gcd hb.ne' hk.ne',Finsupp.inf_apply]
      omega
    have he : y+1=X*B := (Nat.mul_div_cancel' (((denominator106 hx hxy).mp hd) 1 (by decide))).symm
    refine ⟨hkp,?_⟩
    rw [he,Nat.factorization_mul hx0.ne' hb.ne',Finsupp.add_apply]
    have := greater p hp hpn
    omega

end Stage111
