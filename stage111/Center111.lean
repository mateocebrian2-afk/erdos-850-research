import Cube111

/-! No rank condition. If the center has no rise above three, its
complementary quotient must exceed the step denominator ratio. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2300000

private theorem threePrime111 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) : 30≤p*q*r := by
  have limits {n : ℕ} (hn : n.Prime) : n=2 ∨ n=3 ∨ 5≤n := by
    have := hn.two_le
    have : n≠4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hn
    omega
  have := limits hp
  have := limits hq
  have := limits hr
  rcases (show (2≤p ∧ 3≤q ∧ 5≤r) ∨ (2≤p ∧ 5≤q ∧ 3≤r) ∨
      (3≤p ∧ 2≤q ∧ 5≤r) ∨ (3≤p ∧ 5≤q ∧ 2≤r) ∨
      (5≤p ∧ 2≤q ∧ 3≤r) ∨ (5≤p ∧ 3≤q ∧ 2≤r) by omega)
    with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;>
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

theorem smallCenter111 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : y+1∣(x+1)^3) :
    ∃ k : ℕ, (x+1)^3=(y+1)*k ∧ 31≤k ∧
      ∀ p : ℕ, p.Prime → p∣x*(x+2) → p∣k-1 := by
  obtain ⟨k,hk⟩ := hd
  have hk1 : 1<k := by
    have hh : 0<(y+1)*k := by rw [←hk];positivity
    have h0 := Nat.pos_of_mul_pos_left hh
    by_contra! h
    rw [show k=1 by omega,mul_one] at hk
    exact noBase98 hx hxy hs (i:=1) (by decide) (p:=x+1) (by omega)
      (a:=1) (by decide) (pow_one _).symm hk.symm
  have hpall (p : ℕ) (hp : p.Prime) (hpx : p∣x*(x+2)) : p∣k-1 := by
    have hpd : p∣y-x := by
      rcases hp.dvd_mul.mp hpx with h|h
      · exact Nat.dvd_sub ((hs 0 (by decide) p hp).mp h) h
      rw [show y-x=y+2-(x+2) by omega]
      exact Nat.dvd_sub ((hs 2 (by decide) p hp).mp h) h
    have hpy : ¬p∣y+1 := by
      intro hh
      have hh' := (hs 1 (by decide) p hp).mpr hh
      apply hp.not_dvd_one
      rcases hp.dvd_mul.mp hpx with h|h
      · simpa using Nat.dvd_sub hh' h
      simpa using Nat.dvd_sub h hh'
    have hP : p∣x*(x+2)*(x+1) := dvd_mul_of_dvd_left hpx _
    have he : x*(x+2)*(x+1)=y-x+(y+1)*(k-1) := by
      have h := show x*(x+2)*(x+1)+(x+1)=(y+1)*k by rw [←hk];ring
      rw [show k=k-1+1 by omega, mul_add (y+1), mul_one] at h
      omega
    rw [he,Nat.dvd_add_right hpd] at hP
    exact (hp.dvd_mul.mp hP).resolve_left hpy
  obtain ⟨p,q,hp,hq,hpq,hpx,hqx⟩ := twoPrimes98 hx hxy hs (i:=0) (by decide)
  obtain ⟨r,hr,hr2,hrx⟩ : ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r∣x+2 := by
    obtain ⟨a,b,ha,hb,hab,ha',hb'⟩ := twoPrimes98 hx hxy hs (i:=2) (by decide)
    by_cases h : a=2
    · exact ⟨b,hb,by omega,hb'⟩
    exact ⟨a,ha,h,ha'⟩
  have hd : ¬r∣x := by
    intro hh
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      (by simpa using Nat.dvd_sub hrx hh))
  have hpr : p≠r := by rintro rfl;exact hd hpx
  have hqr : q≠r := by rintro rfl;exact hd hqx
  have hdv := ((Nat.coprime_primes hp hr).mpr hpr).mul_left ((Nat.coprime_primes hq hr).mpr hqr)
  have hl := Nat.le_of_dvd (show 0<k-1 by omega) (hdv.mul_dvd_of_dvd_of_dvd
    (((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd
      (hpall p hp (dvd_mul_of_dvd_left hpx _)) (hpall q hq (dvd_mul_of_dvd_left hqx _)))
    (hpall r hr (dvd_mul_of_dvd_right hrx _)))
  exact ⟨k,hk,by have := threePrime111 hp hq hr hpq hpr hqr;omega,hpall⟩

end Stage111
