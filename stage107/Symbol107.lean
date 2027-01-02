import RowsSymbol107

/-! No positive power of T+1 can be a monomial in the endpoint
multipliers, even when their supports are arbitrarily large. -/
namespace Stage107
open Stage98 Stage95 Stage106
set_option maxHeartbeats 1800000

private theorem baseSymbol107 {A C E m n k : ℕ}
    (hA : 1<A) (hc : A.Coprime C) (hE : E<A) (hm : 0<m) (hk : 0<k)
    (he : A^m*C^n=E^k) :
    ∃ p a u : ℕ, 1<p ∧ 0<a ∧ 0<u ∧ A=p^u ∧ A^m=(p^a)^k := by
  have hh : IsUnit (gcd (A^m) (C^n)) := by
    apply Nat.isUnit_iff.mpr
    exact (hc.pow m n).gcd_eq_one
  obtain ⟨U,hu⟩ := exists_eq_pow_of_mul_eq_pow hh he
  have hu' : U≤E := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    rw [←hu,←he]
    have hmp : 0<A^m := by positivity
    have hc' : 0<C^n := by
      by_contra! h
      rw [show C^n=0 by omega,mul_zero] at he
      have hh := (hc.pow m n).gcd_eq_one
      rw [show C^n=0 by omega,Nat.gcd_zero_right] at hh
      have := Nat.one_lt_pow hm.ne' hA
      omega
    exact Nat.le_mul_of_pos_right _ hc'
  have hu0 : 0<U := by
    by_contra! h
    rw [show U=0 by omega,zero_pow hk.ne'] at hu
    have := Nat.one_lt_pow hm.ne' hA
    omega
  have hg := Nat.gcd_pos_of_pos_left m hk
  have ha := Nat.div_pos (Nat.gcd_le_left m hk) hg
  have hb := Nat.div_pos (Nat.gcd_le_right k hm) hg
  have hm' : U^(k/Nat.gcd k m)=A^(m/Nat.gcd k m) := by
    apply (Nat.pow_left_inj hg.ne').mp
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left k m),
      Nat.div_mul_cancel (Nat.gcd_dvd_right k m),hu]
  obtain ⟨p,hp,ex,ey⟩ := commBase98 hu0 (by omega) ha hb
    (Nat.coprime_div_gcd_div_gcd hg) hm'
  exact ⟨p,_,_,hp,hb,ha,ey,by rw [hu,ex]⟩

theorem independentSymbol107 {x y t m n k : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : monotone106 x y)
    (ht : 2*(y-x)=t*block95 x) (hk : 0<k) :
    (y/x)^m*((y+2)/(x+2))^n ≠ (t+1)^k := by
  obtain ⟨A,C,hA,hC,hcop,ha,hc,he,hf,hsA,hsC⟩ := rowsSymbol107 hx hxy hs hm ht
  rw [ha,Nat.mul_div_cancel_left _ hx]
  have hc' : (x*A+2)/(x+2)=C := by rw [←ha,hc,Nat.mul_div_cancel_left _ (by omega : 0<x+2)]
  rw [hc']
  intro h
  obtain ⟨l,hl,hlA⟩ := Nat.exists_prime_and_dvd hA.ne'
  obtain ⟨r,hr,hrC⟩ := Nat.exists_prime_and_dvd hC.ne'
  have sep {s : ℕ} (hp : s.Prime) (hd : s∣A) (hd' : s∣C) : False := by
    have := Nat.dvd_gcd hd hd'
    rw [hcop.gcd_eq_one] at this
    exact hp.not_dvd_one this
  have hne : l≠r := by rintro rfl; exact sep hl hlA hrC
  have h1 := (hsA l hl hlA).2
  have h2 := (hsC r hr hrC).2
  have ht2 : 2<t := by
    have hd := ((Nat.coprime_primes hl hr).mpr hne).mul_dvd_of_dvd_of_dvd h1 h2
    have := Nat.le_of_dvd (show 0<t+1 by omega) hd
    nlinarith [hl.two_le,hr.two_le]
  have hm' : 0<m := by
    by_contra! h0
    rw [show m=0 by omega,pow_zero,one_mul] at h
    exact sep hl hlA (hl.dvd_of_dvd_pow (by rw [h]; exact h1.trans (dvd_pow_self _ hk.ne') : l∣C^n))
  have hn' : 0<n := by
    by_contra! h0
    rw [show n=0 by omega,pow_zero,mul_one] at h
    exact sep hr (hr.dvd_of_dvd_pow (show r∣A^m by rw [h]; exact h2.trans (dvd_pow_self _ hk.ne'))) hrC
  have hx6 : 6≤x := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  obtain ⟨p,a,u,hp,hpa,hpu,ep,ep'⟩ := baseSymbol107 hA hcop
    (by nlinarith only [he,Nat.mul_lt_mul_of_pos_left (show 2<(x+1)*(x+2) by nlinarith) (show 0<t by omega)])
    hm' hk h
  obtain ⟨q,b,v,hq,hqb,hqv,eq,eq'⟩ := baseSymbol107 hC hcop.symm
    (by nlinarith only [hf,Nat.mul_lt_mul_of_pos_left (show 2<(x+1)*x by nlinarith) (show 0<t by omega)])
    hn' hk ((mul_comm _ _).trans h)
  have he' : p^a*q^b=t+1 := by
    apply (Nat.pow_left_inj hk.ne').mp
    rw [mul_pow,←ep',←eq',h]
  have hpA : p∣A := by rw [ep]; exact dvd_pow_self _ hpu.ne'
  have hqC : q∣C := by rw [eq]; exact dvd_pow_self _ hqv.ne'
  have hp' (s : ℕ) (hsp : s.Prime) (hd : s∣p) := (hsA s hsp (hd.trans hpA)).1
  have hq' (s : ℕ) (hsp : s.Prime) (hd : s∣q) := (hsC s hsp (hd.trans hqC)).1
  rw [ep] at ha he
  rw [eq] at hc hf
  exact pairSymbol107 hx6 hxy ht2 hs hp hq (Nat.Coprime.of_dvd hpA hqC hcop) hp' hq' hpa hqb he' ha hc he hf

end Stage107
