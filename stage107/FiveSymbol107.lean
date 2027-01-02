import JoinSymbol107

/-! Even if 3 divides T+1, the rank is at least five. Keep K when
3 divides the central multiplier and keep T+1 in the other case. -/
namespace Stage107
open Stage98 Stage95 Stage106
set_option maxHeartbeats 2300000

private theorem leftCoprimeSymbol107 {a K t : ℕ} (ht : t=2*(K+1))
    (hs : ∀ p : ℕ, p.Prime → p∣a → p∣t+1) (h3 : ¬3∣a) :
    a.Coprime K ∧ a.Coprime (K+1) := by
  constructor
  · apply Nat.coprime_of_dvd
    intro p hp hpa hpk
    have hd : p∣3 := by
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hpk 2)).mp
      rw [show 2*K+3=t+1 by omega]
      exact hs p hp hpa
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
    exact h3 hpa
  apply Nat.coprime_of_dvd
  intro p hp hpa hpj
  have hd := hs p hp hpa
  rw [ht] at hd
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpj 2)).mp hd)

private theorem rightCoprimeSymbol107 {b K t : ℕ} (ht : t=2*(K+1))
    (hs : ∀ p : ℕ, p.Prime → p∣b → p∣K) (h3 : ¬3∣b) :
    (t+1).Coprime b ∧ b.Coprime (K+1) := by
  constructor
  · apply Nat.coprime_of_dvd
    intro p hp hpe hpb
    have hd : p∣3 := by
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_right (hs p hp hpb) 2)).mp
      rw [show 2*K+3=t+1 by omega]
      exact hpe
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
    exact h3 hpb
  apply Nat.coprime_of_dvd
  intro p hp hpb hpj
  exact hp.not_dvd_one ((Nat.dvd_add_right (hs p hp hpb)).mp hpj)

theorem fiveSymbol107 {x y t K i j k l n r s u v z : ℕ}
    (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : monotone106 x y)
    (ht : 2*(y-x)=t*block95 x) (hT : t=2*(K+1)) (hk : 0<K)
    (h : (y/x)^i*((y+2)/(x+2))^j*(if 3∣(y+1)/(x+1) then K else t+1)^k*
      ((y+1)/(x+1))^l*(K+1)^n =
      (y/x)^r*((y+2)/(x+2))^s*(if 3∣(y+1)/(x+1) then K else t+1)^u*
      ((y+1)/(x+1))^v*(K+1)^z) :
    i=r ∧ j=s ∧ k=u ∧ l=v ∧ n=z := by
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
  have hEJ : (t+1).Coprime (K+1) := by
    rw [show t+1=K+1+(K+1+1) by omega]
    exact (Nat.coprime_self_add_right.mpr
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))).symm
  have hKJ : K.Coprime (K+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  rw [ha',hc',hb'] at h
  by_cases h3 : 3∣B
  · simp only [if_pos h3] at h
    have h3x := hsB 3 Nat.prime_three h3
    have h3a : ¬3∣A := by
      intro hd
      have := (hsA 3 Nat.prime_three hd).1
      omega
    have h3c : ¬3∣C := by
      intro hd
      have := (hsC 3 Nat.prime_three hd).1
      omega
    obtain ⟨ak,aj⟩ := leftCoprimeSymbol107 hT (fun p hp hd => (hsA p hp hd).2) h3a
    obtain ⟨ck,cj⟩ := leftCoprimeSymbol107 hT (fun p hp hd => (hsC p hp hd).2) h3c
    have hh : A^i*C^j*(A*C)^0*B^l*K^k*(K+1)^n=A^r*C^s*(A*C)^0*B^v*K^u*(K+1)^z := by
      simp only [pow_zero,mul_one]
      rw [mul_right_comm (A^i*C^j) (B^l),mul_right_comm (A^r*C^s) (B^v)]
      exact h
    obtain ⟨hl,hr,hj⟩ := separateSymbol107 (A:=A) (C:=C) (B:=B)
      (by omega) (by omega) (by positivity) (by omega) hk
      (fun p _ hd => dvd_mul_of_dvd_left hd _) (fun p _ hd => dvd_mul_of_dvd_right hd _)
      hsup (ak.mul_left ck) (aj.mul_left cj) hKJ hh
    have hl' : (y/x)^i*((y+2)/(x+2))^j*(t+1)^0=(y/x)^r*((y+2)/(x+2))^s*(t+1)^0 := by
      simpa only [ha',hc',pow_zero] using hl
    obtain ⟨h1,h2,_⟩ := rankSymbol107 hx hxy hs hm ht hl'
    obtain ⟨h4,h3'⟩ := centerRankSymbol107 hx hxy hs ht hT hb hk' hkb hr
    exact ⟨h1,h2,h3',h4,(Nat.pow_right_inj (by omega : 1<K+1)).mp hj⟩
  simp only [if_neg h3] at h
  obtain ⟨eb,bj⟩ := rightCoprimeSymbol107 hT hsup h3
  have hh : A^i*C^j*(t+1)^k*B^l*B^0*(K+1)^n=A^r*C^s*(t+1)^u*B^v*B^0*(K+1)^z := by
    simpa only [pow_zero,mul_one] using h
  obtain ⟨hl,hr,hj⟩ := separateSymbol107 (A:=A) (C:=C) (B:=B)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun p hp hd => (hsA p hp hd).2) (fun p hp hd => (hsC p hp hd).2)
    (fun _ _ hd => hd) eb hEJ bj hh
  rw [←ha',←hc'] at hl
  obtain ⟨h1,h2,h3'⟩ := rankSymbol107 hx hxy hs hm ht hl
  simp only [pow_zero,mul_one] at hr
  exact ⟨h1,h2,h3',(Nat.pow_right_inj hB).mp hr,(Nat.pow_right_inj (by omega : 1<K+1)).mp hj⟩

end Stage107
