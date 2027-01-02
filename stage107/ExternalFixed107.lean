import SupportFixed107

/-! Three primes in the shifted step. If each endpoint multiplier
is a prime power, a third prime must miss both lower endpoints. -/
namespace Stage107
open Stage95 Stage98 Stage106
set_option maxHeartbeats 1500000

private theorem singleFixed107 {p a : ℕ} (hp : p.Prime) (ha : 0<a)
    (hu : ∀ s : ℕ, s.Prime → s∣a → s=p) :
    a=p^(a.factorization p) := by
  apply Nat.factorization_inj ha.ne' (show _ ≠ 0 by have := hp.pos; positivity)
  rw [hp.factorization_pow]
  ext s
  by_cases hs : s=p
  · subst s; simp
  have hh : a.factorization s=0 := by
    by_cases h : s.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hs (hu s h hd))
    exact Nat.factorization_eq_zero_of_non_prime _ h
  simp [hh,hs]

theorem thirdStepFixed107 {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (he : 2*(y-x)=t*block95 x) :
    ∃ p r l : ℕ, p.Prime ∧ r.Prime ∧ l.Prime ∧ p≠r ∧ l≠p ∧ l≠r ∧
      p∣y/x ∧ r∣(y+2)/(x+2) ∧ p*r*l∣t+1 := by
  have hx6 : 6≤x := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  have ht : 0<t := Nat.pos_of_mul_pos_right (b:=block95 x) (by omega)
  have hm := (denominator106 hx hxy).mp hd
  obtain ⟨a,ha⟩ := (show x∣y from hm 0 (by decide))
  obtain ⟨b,hb⟩ := hm 2 (by decide)
  have ha1 : 1<a := Nat.lt_of_mul_lt_mul_left (show x*1<x*a by omega)
  have hb1 : 1<b := Nat.lt_of_mul_lt_mul_left (show (x+2)*1<(x+2)*b by omega)
  obtain ⟨h0,h2,hc,h⟩ := supportFixed107 hx hxy hs ha hb he
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd ha1.ne'
  obtain ⟨r,hr,hrb⟩ := Nat.exists_prime_and_dvd hb1.ne'
  have sep {s : ℕ} (hpr : s.Prime) (ha' : s∣a) (hb' : s∣b) : False := by
    have := Nat.dvd_gcd ha' hb'
    rw [hc.gcd_eq_one] at this
    exact hpr.not_dvd_one this
  have hpr : p≠r := by rintro rfl; exact sep hp hpa hrb
  have hdv := ((Nat.coprime_primes hp hr).mpr hpr).mul_dvd_of_dvd_of_dvd
    (((h p hp).1.mp hpa).2.1) (((h r hr).2.mp hrb).2.1)
  have hh : ∃ l : ℕ, l.Prime ∧ l∣t+1 ∧ l≠p ∧ l≠r := by
    by_contra hn
    have hea : a=p^(a.factorization p) := by
      apply singleFixed107 hp (by omega)
      intro s hq hd'
      by_contra hn'
      exact hn ⟨s,hq,((h s hq).1.mp hd').2.1,hn',by rintro rfl;exact sep hq hd' hrb⟩
    have heb : b=r^(b.factorization r) := by
      apply singleFixed107 hr (by omega)
      intro s hq hd'
      by_contra hn'
      exact hn ⟨s,hq,((h s hq).2.mp hd').2.1,by rintro rfl;exact sep hq hpa hd',hn'⟩
    apply hn
    exact thirdFixed107 (u:=a.factorization p) (v:=b.factorization r) hx6 ht hp hr hpr
      (by rw [←hea]; exact h0) (by rw [←heb]; exact h2) hdv
  obtain ⟨l,hl,hl',hlp,hlr⟩ := hh
  have hlc := ((Nat.coprime_primes hp hl).mpr hlp.symm).mul_left
    ((Nat.coprime_primes hr hl).mpr hlr.symm)
  refine ⟨p,r,l,hp,hr,hl,hpr,hlp,hlr,?_,?_,hlc.mul_dvd_of_dvd_of_dvd hdv hl'⟩
  · rw [ha,Nat.mul_div_cancel_left _ hx]
    exact hpa
  rw [hb,Nat.mul_div_cancel_left _ (show 0<x+2 by omega)]
  exact hrb

theorem externalFixed107 {x y t p r u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (he : 2*(y-x)=t*block95 x)
    (hp : p.Prime) (hr : r.Prime) (ha : y=x*p^u) (hb : y+2=(x+2)*r^v) :
    ∃ l : ℕ, l.Prime ∧ l∣t+1 ∧ ¬l∣x*(x+2) := by
  have hx6 : 6≤x := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  have ht : 0<t := Nat.pos_of_mul_pos_right (b:=block95 x) (by omega)
  obtain ⟨h0,h2,hc,h⟩ := supportFixed107 hx hxy hs ha hb he
  have hu : p∣p^u := dvd_pow_self p (by rintro rfl; rw [pow_zero,mul_one] at ha; omega)
  have hv : r∣r^v := dvd_pow_self r (by rintro rfl; rw [pow_zero,mul_one] at hb; omega)
  have hpr : p≠r := by
    rintro rfl
    have := Nat.dvd_gcd hu hv
    rw [hc.gcd_eq_one] at this
    exact hp.not_dvd_one this
  have hdv := ((Nat.coprime_primes hp hr).mpr hpr).mul_dvd_of_dvd_of_dvd
    (((h p hp).1.mp hu).2.1) (((h r hr).2.mp hv).2.1)
  obtain ⟨l,hl,hd,hlp,hlr⟩ := thirdFixed107 hx6 ht hp hr hpr h0 h2 hdv
  have l0 : ¬l∣p^u := fun h' => hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow h'))
  have l2 : ¬l∣r^v := fun h' => hlr ((Nat.prime_dvd_prime_iff_eq hl hr).mp (hl.dvd_of_dvd_pow h'))
  rw [(h l hl).1] at l0
  rw [(h l hl).2] at l2
  refine ⟨l,hl,hd,?_⟩
  intro hh
  rcases hl.dvd_mul.mp hh with hv'|hv'
  · apply l0
    refine ⟨hv',hd,?_⟩
    intro hl'
    have h' : ¬4∣x+2 := fun hd' => l2 ⟨by rw [hl']; omega,hd,fun _ => hd'⟩
    subst l
    omega
  apply l2
  refine ⟨hv',hd,?_⟩
  intro hl'
  have h' : ¬4∣x := fun hd' => l0 ⟨by rw [hl']; omega,hd,fun _ => hd'⟩
  subst l
  omega

end Stage107
