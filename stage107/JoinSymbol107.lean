import SeparateSymbol107

/-! Full multiplicative rank of the six numbers A,C,T+1,B,K,K+1 when
T=2(K+1), K>0 and 3 does not divide T+1. -/
namespace Stage107
open Stage98 Stage95 Stage106
set_option maxHeartbeats 1800000

theorem joinSymbol107 {x y t K i j k l m n r s u v w z : ℕ}
    (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : monotone106 x y)
    (ht : 2*(y-x)=t*block95 x) (hT : t=2*(K+1)) (hk : 0<K) (h3 : ¬3∣t+1)
    (h : (y/x)^i*((y+2)/(x+2))^j*(t+1)^k*((y+1)/(x+1))^l*K^m*(K+1)^n =
      (y/x)^r*((y+2)/(x+2))^s*(t+1)^u*((y+1)/(x+1))^v*K^w*(K+1)^z) :
    i=r ∧ j=s ∧ k=u ∧ l=v ∧ m=w ∧ n=z := by
  obtain ⟨A,C,hA,hC,_,ha,hc,_,_,hsA,hsC⟩ := rowsSymbol107 hx hxy hs hm ht
  obtain ⟨B,hB,hb,he,hsB⟩ := central107 hx hxy hs hm ht
  have ha' : y/x=A := by rw [ha,Nat.mul_div_cancel_left _ hx]
  have hc' : (y+2)/(x+2)=C := by rw [hc,Nat.mul_div_cancel_left _ (by omega : 0<x+2)]
  have hb' : (y+1)/(x+1)=B := by rw [hb,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  have heq : B+K=(K+1)*(x+1)^2 := by rw [hT] at he; linarith only [he]
  have hkb : K<B := by
    have hh := Nat.mul_le_mul_left (K+1) (show 2≤(x+1)^2 by nlinarith)
    omega
  have hsup (p : ℕ) (hp : p.Prime) (hd : p∣B) : p∣K := by
    apply (Nat.dvd_add_right hd).mp
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_pow (hsB p hp hd) (by decide)) _
  have hk' : 1<K := by
    obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd hB.ne'
    exact hp.one_lt.trans_le (Nat.le_of_dvd hk (hsup p hp hpb))
  have hEK : (t+1).Coprime K := by
    apply Nat.coprime_of_dvd
    intro p hp hpe hpk
    have hd : p∣3 := by
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hpk 2)).mp
      rw [show 2*K+3=t+1 by omega]
      exact hpe
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
    exact h3 hpe
  have hEJ : (t+1).Coprime (K+1) := by
    rw [show t+1=K+1+(K+1+1) by omega]
    exact (Nat.coprime_self_add_right.mpr
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))).symm
  have hKJ : K.Coprime (K+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  rw [ha',hc',hb'] at h
  obtain ⟨hl,hr,hj⟩ := separateSymbol107 (A:=A) (C:=C) (B:=B)
    (by omega) (by omega) (by omega) (by omega) hk
    (fun p hp hd => (hsA p hp hd).2) (fun p hp hd => (hsC p hp hd).2)
    hsup hEK hEJ hKJ h
  rw [←ha',←hc'] at hl
  obtain ⟨h1,h2,h3'⟩ := rankSymbol107 hx hxy hs hm ht hl
  obtain ⟨h4,h5⟩ := centerRankSymbol107 hx hxy hs ht hT hb hk' hkb hr
  exact ⟨h1,h2,h3',h4,h5,(Nat.pow_right_inj (by omega : 1<K+1)).mp hj⟩

end Stage107

