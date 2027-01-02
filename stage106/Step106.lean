import Main106

/-! A necessary condition on the integer T=2(y-x)/(x(x+1)(x+2))
in the remaining case. The same three primes occur in the sixfold test. -/
namespace Stage106
open Stage95 Stage96 Stage98
set_option maxHeartbeats 1500000

private theorem highPower106 {a n p k : ℕ} (ha : 0<a) (hn : 0<n)
    (hp : p.Prime) (he : (k+1)*a.factorization p < (a*n).factorization p) :
    p^(k*a.factorization p+1)∣n := by
  rw [Nat.factorization_mul ha.ne' hn.ne',Finsupp.add_apply] at he
  rw [add_mul,one_mul] at he
  exact (hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)

private theorem sidePrime106 {x y i n p : ℕ} (hx : 0<x) (hxy : x<y)
    (hd : monotone106 x y) (hi : i=0 ∨ i=2) (he : y+i=(x+i)*n)
    (hp : rise106 x y i p 4) :
    p∣(n.gcd (y-x)) ∧ p^((x+i).factorization p)∣(n.gcd (y-x)) ∧
      (p=2 → 4∣n.gcd (y-x)) := by
  have hn : 0<n := Nat.pos_of_mul_pos_left (a:=x+i) (by rw [←he]; omega)
  have ho : x+i∣y-x := by
    rw [show y-x=y+i-(x+i) by omega]
    exact Nat.dvd_sub (hd i (by omega)) (dvd_refl _)
  have hv := hp.2.2
  rw [he] at hv
  have h := highPower106 (k:=3) (by omega) hn hp.1 hv
  have ha := hp.1.factorization_pos_of_dvd (by omega : x+i≠0) hp.2.1
  have hh : p^((x+i).factorization p) ∣ n.gcd (y-x) := Nat.dvd_gcd
    ((pow_dvd_pow p (by omega : (x+i).factorization p ≤ 3*(x+i).factorization p+1)).trans h)
    (((hp.1.pow_dvd_iff_le_factorization (by omega : x+i≠0)).mpr le_rfl).trans ho)
  refine ⟨(dvd_pow_self _ ha.ne').trans hh,hh,?_⟩
  rintro rfl
  have h4 : 4∣n := (pow_dvd_pow 2 (show 2≤3*(x+i).factorization 2+1 by omega)).trans h
  have h4' : 4∣y+i := he.symm ▸ dvd_mul_of_dvd_right h4 (x+i)
  have h0 := hd 0 (by decide)
  have h2 := hd 2 (by decide)
  have h2' := hp.2.1
  have ht : 4∣x+i := by
    by_contra ht
    rcases hi with rfl|rfl
    · have h' := (show 4∣x+2 by omega).trans h2
      omega
    have h' := (show 4∣x+0 by omega).trans h0
    omega
  exact Nat.dvd_gcd h4 (ht.trans ho)

theorem step106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1) :
    ∃ t p q r : ℕ, 2*(y-x)=t*block95 x ∧ 2<t ∧ p≠q ∧ p≠r ∧ q≠r ∧
      rise106 x y 0 p 4 ∧ rise106 x y 1 q 6 ∧ rise106 x y 2 r 4 ∧
      (rise106 x y 0 p 6 ∨ rise106 x y 2 r 6) ∧
      p*r∣t+1 ∧ p^(x.factorization p)*r^((x+2).factorization r)∣2*(t+1) ∧
      q^(2*(x+1).factorization q)∣t-2 := by
  obtain ⟨p,q,r,hpq,hpr,hqr,hp,hq,hr,hu⟩ := noLoss106 hx hxy hs hd
  have ha := (denominator106 hx hxy).mp hd
  have hm := massGap95 hxy
  rw [mass95,Nat.gcd_eq_left (show x∣y from ha 0 (by decide)),Nat.gcd_eq_left (ha 1 (by decide)),
    Nat.gcd_eq_left (ha 2 (by decide))] at hm
  obtain ⟨t,ht⟩ := hm
  have he : 2*(y-x)=t*block95 x := ht.trans (mul_comm _ _)
  have hn (i : ℕ) (hi : i≤2) : y+i=(x+i)*part95 (y+i) (x+i) 1 := by
    rw [part95,pow_one,Nat.gcd_comm,Nat.gcd_eq_left (ha i hi),Nat.mul_div_cancel' (ha i hi)]
  obtain ⟨h0,h0',h0e⟩ := sidePrime106 hx hxy ha (Or.inl rfl) (hn 0 (by decide)) hp
  obtain ⟨h2,h2',h2e⟩ := sidePrime106 hx hxy ha (Or.inr rfl) (hn 2 (by decide)) hr
  obtain ⟨hf,hg⟩ := riseCongruences96 hx hxy he
  simp only [risePart96,pow_one,show 2+2*t=2*(t+1) by ring] at hf
  have hsides : p*r∣t+1 := by
    by_cases h : p=2
    · have hh := (mul_dvd_mul (h0e h) h2).trans hf
      rw [h]
      rw [show 4*r=2*(2*r) by ring] at hh
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hh
    by_cases h' : r=2
    · have hh := (mul_dvd_mul h0 (h2e h')).trans hf
      rw [h']
      rw [show p*4=2*(p*2) by ring] at hh
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hh
    exact (((Nat.coprime_primes hp.1 Nat.prime_two).mpr h).mul_left
      ((Nat.coprime_primes hr.1 Nat.prime_two).mpr h')).dvd_of_dvd_mul_left
      ((mul_dvd_mul h0 h2).trans hf)
  have ht2 : 2<t := by
    have hh := Nat.le_of_dvd (show 0<t+1 by omega) hsides
    nlinarith [hp.1.two_le,hr.1.two_le]
  refine ⟨t,p,q,r,he,ht2,hpq,hpr,hqr,hp,hq,hr,hu,hsides,(mul_dvd_mul h0' h2').trans hf,?_⟩
  have hc := hn 1 (by decide)
  have hv := hq.2.2
  rw [hc] at hv
  have hq' := highPower106 (k:=5) (by omega : 0<x+1)
    (partPos95 (by omega : 0<y+1) _ _) hq.1 hv
  have hdiv : q^((x+1).factorization q)∣y-x := by
    have hd' : x+1∣y-x := by simpa using Nat.dvd_sub (ha 1 (by decide)) (dvd_refl (x+1))
    exact ((hq.1.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mpr le_rfl).trans hd'
  apply dvd_trans _ ((Nat.modEq_iff_dvd' ht2.le).mp hg)
  apply Nat.dvd_gcd
  · exact (pow_dvd_pow _ (by omega : 2*(x+1).factorization q≤5*(x+1).factorization q+1)).trans hq'
  rw [mul_comm 2,pow_mul]
  exact pow_dvd_pow_of_dvd hdiv _
end Stage106
