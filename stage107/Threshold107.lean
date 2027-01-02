import MinorSymbol107

/-! How a high central valuation propagates when the sixth factor is dependent. -/
namespace Stage107
open Stage95 Stage98 Stage106
set_option maxHeartbeats 1500000

def freeSix107 (A C E B K J : ℕ) : Prop :=
  ∀ i j k l m n r s u v w z : ℕ,
    A^i*C^j*E^k*B^l*K^m*J^n=A^r*C^s*E^u*B^v*K^w*J^z →
    i=r ∧ j=s ∧ k=u ∧ l=v ∧ m=w ∧ n=z

private theorem scale107 {X B J K s p : ℕ} (hX : 0<X) (hB : 0<B)
    (hJ : 0<J) (hK : 0<K) (hc : K.Coprime J)
    (he : s*B+K=J*X^2) (hp : p.Prime) (hd : p∣K)
    (hv : K.factorization p < B.factorization p) :
    K.factorization p=2*X.factorization p := by
  let k := K.factorization p
  have hn : ¬p∣J := by
    intro hh
    have := Nat.dvd_gcd hd hh
    rw [hc.gcd_eq_one] at this
    exact hp.not_dvd_one this
  have hf : (J*X^2).factorization p=2*X.factorization p := by
    rw [Nat.factorization_mul hJ.ne' (by positivity),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,zero_add]
  have h1 : p^(k+1)∣s*B := dvd_mul_of_dvd_right ((hp.pow_dvd_iff_le_factorization hB.ne').mpr hv) _
  have h2 : p^k∣J*X^2 := by
    rw [←he]
    exact dvd_add ((pow_dvd_pow p (Nat.le_succ k)).trans h1)
      ((hp.pow_dvd_iff_le_factorization hK.ne').mpr le_rfl)
  have h3 : ¬p^(k+1)∣J*X^2 := by
    rw [←he,Nat.dvd_add_right h1]
    exact Nat.pow_succ_factorization_not_dvd hK.ne' hp
  rw [hp.pow_dvd_iff_le_factorization (by positivity),hf] at h2 h3
  change k=_
  omega

theorem threshold107 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    {q : ℕ} (hq : rise106 x y 1 q 6) (hq3 : q≠3)
    {p : ℕ} (hp : p.Prime) (hpd : p∣K) (hp3 : p≠3) :
    K.factorization p=2*(x+1).factorization p ∧ rise106 x y 1 p 6 := by
  have hm := (denominator106 hx hxy).mp hd
  obtain ⟨B,hb,hB,he,_⟩ := central107 hx hxy hs hm ht
  obtain ⟨hj,_,hc,_⟩ := privatePrime107 hx hxy hs hd ht hred
  have hk : 0<K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  obtain ⟨s,hjs,hsq⟩ : ∃ s : ℕ, s*B+K=J*(x+1)^2 ∧ ¬q∣s := by
    rcases hred with ⟨h,h'⟩|⟨ho,h,h'⟩
    · rw [h] at he
      exact ⟨1,by linarith only [he,h'],hq.1.not_dvd_one⟩
    rw [h] at he
    refine ⟨2,by omega,?_⟩
    intro hd'
    have hq2 := (Nat.prime_dvd_prime_iff_eq hq.1 Nat.prime_two).mp hd'
    have hqX := hq.2.1
    have hqY := dvd_mul_of_dvd_right (dvd_pow hqX (by decide : 2≠0)) J
    rw [hq2] at hqY
    omega
  have hsum : J=K+s := by
    rcases hred with ⟨h,h'⟩|⟨ho,h,h'⟩
    · rw [h] at he
      have hh : s*B=1*B := by linarith only [he,h',hjs]
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0<B) hh
      omega
    rw [h] at he
    have hh : s*B=2*B := by omega
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0<B) hh
    omega
  obtain ⟨Z,M,V,ha,_,hM,_,_,hm',_⟩ := liftCenter107 (by omega : 0<B) hB (hsum ▸ hjs) hq hsq
  have hqk : q∣K := by rw [hM];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hv := hq.2.2
  rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hv
  have hvk : K.factorization q=2*(x+1).factorization q := by
    have hM0 : M≠0 := by intro hh;rw [hh,mul_zero] at hM;omega
    rw [hM,Nat.factorization_mul (pow_ne_zero _ hq.1.ne_zero) hM0,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hm',add_zero,hq.1.factorization_pow,Finsupp.single_eq_same]
  have hdet : B.factorization p*K.factorization q=B.factorization q*K.factorization p := by
    by_contra hne
    apply hn
    intro i j k l m n r s u v w z h
    apply minorSymbol107 hx hxy hs hd ht hred hp hq.1 hpd hqk hp3 hq3 _ h
    rwa [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  have hkp := hp.factorization_pos_of_dvd hk.ne' hpd
  have hqpos := hq.1.factorization_pos_of_dvd hk.ne' hqk
  have hvp : 5*K.factorization p < 2*B.factorization p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=K.factorization q)
    linarith only [hdet,Nat.mul_lt_mul_of_pos_right
      (show 5*K.factorization q < 2*B.factorization q by omega) hkp]
  have hh := scale107 (by omega : 0<x+1) (by omega) (by omega) hk hc hjs hp hpd (by omega)
  refine ⟨hh,hp,(hp.dvd_iff_one_le_factorization (by omega : x+1≠0)).mpr (by omega),?_⟩
  rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
  omega
end Stage107
