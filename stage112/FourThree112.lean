import Global111

/-! Four odd prime factors forced by the two endpoints when X is even. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

private theorem sortedThree112 {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp2 : 2<p) (hpq : p<q) (hqr : q<r) (hrs : r<s) :
    1155≤p*q*(r*s) := by
  have limits {n : ℕ} (hn : n.Prime) : n=2 ∨ n=3 ∨ n=5 ∨ n=7 ∨ 11≤n := by
    have := hn.two_le
    have hn4 : n≠4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hn
    have hn6 : n≠6 := by rintro rfl;exact (by decide : ¬Nat.Prime 6) hn
    have hn8 : n≠8 := by rintro rfl;exact (by decide : ¬Nat.Prime 8) hn
    have hn9 : n≠9 := by rintro rfl;exact (by decide : ¬Nat.Prime 9) hn
    have hn10 : n≠10 := by rintro rfl;exact (by decide : ¬Nat.Prime 10) hn
    omega
  have := limits hp
  have := limits hq
  have := limits hr
  have := limits hs
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega : 3≤p) (by omega : 5≤q))
    (Nat.mul_le_mul (by omega : 7≤r) (by omega : 11≤s))

private theorem mergeThree112 {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp2 : 2<p) (hpq : p<q) (hrs : r<s) (hpr : p<r) (hqr : q≠r) (hqs : q≠s) :
    1155≤p*q*(r*s) := by
  rcases lt_or_gt_of_ne hqr with h|h
  · exact sortedThree112 hp hq hr hs hp2 hpq h hrs
  rcases lt_or_gt_of_ne hqs with h'|h'
  · rw [show p*q*(r*s)=p*r*(q*s) by ring]
    exact sortedThree112 hp hr hq hs hp2 hpr h h'
  rw [show p*q*(r*s)=p*r*(s*q) by ring]
  exact sortedThree112 hp hr hs hq hp2 hpr hrs h'

private theorem twoThree112 {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) (h2 : ¬2∣x+i) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2<p ∧ p<q ∧ p∣x+i ∧ q∣x+i := by
  obtain ⟨p,q,hp,hq,hpq,hpx,hqx⟩ := twoPrimes98 hx hxy hs hi
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have : p≠2 := by rintro rfl;exact h2 hpx
  have : q≠2 := by rintro rfl;exact h2 hqx
  rcases lt_or_gt_of_ne hpq with h|h
  · exact ⟨p,q,hp,hq,by omega,h,hpx,hqx⟩
  exact ⟨q,p,hq,hp,by omega,h,hqx,hpx⟩

theorem fourThree112 {x y n : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (h2 : 2∣x+1) (hn : 0<n)
    (hd : ∀ p : ℕ, p.Prime → p∣x*(x+2) → p∣n) :
    1155≤n ∧ ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      2<p ∧ p<q ∧ 2<r ∧ r<s ∧ (p*q).Coprime (r*s) ∧ p*q*(r*s)∣n := by
  obtain ⟨p,q,hp,hq,hp2,hpq,hpx,hqx⟩ := twoThree112 hx hxy hs (i:=0) (by decide) (by omega)
  obtain ⟨r,s,hr,hsp,hr2,hrs,hrx,hsx⟩ := twoThree112 hx hxy hs (i:=2) (by decide) (by omega)
  have no {a : ℕ} (ha : a.Prime) (ha2 : 2<a) (hax : a∣x+2) : ¬a∣x := by
    intro hh
    exact ha2.ne ((Nat.prime_dvd_prime_iff_eq ha Nat.prime_two).mp
      (by simpa using Nat.dvd_sub hax hh)).symm
  have hpr : p≠r := by rintro rfl;exact no hr hr2 hrx hpx
  have hqr : q≠r := by rintro rfl;exact no hr hr2 hrx hqx
  have hps : p≠s := by rintro rfl;exact no hsp (by omega) hsx hpx
  have hqs : q≠s := by rintro rfl;exact no hsp (by omega) hsx hqx
  have hc : (p*q).Coprime (r*s) :=
    (((Nat.coprime_primes hp hr).mpr hpr).mul_left ((Nat.coprime_primes hq hr).mpr hqr)).mul_right
      (((Nat.coprime_primes hp hsp).mpr hps).mul_left ((Nat.coprime_primes hq hsp).mpr hqs))
  have hdv := hc.mul_dvd_of_dvd_of_dvd
    (((Nat.coprime_primes hp hq).mpr hpq.ne).mul_dvd_of_dvd_of_dvd
      (hd p hp (dvd_mul_of_dvd_left hpx _)) (hd q hq (dvd_mul_of_dvd_left hqx _)))
    (((Nat.coprime_primes hr hsp).mpr hrs.ne).mul_dvd_of_dvd_of_dvd
      (hd r hr (dvd_mul_of_dvd_right hrx _)) (hd s hsp (dvd_mul_of_dvd_right hsx _)))
  refine ⟨le_trans ?_ (Nat.le_of_dvd hn hdv),p,q,r,s,hp,hq,hr,hsp,hp2,hpq,hr2,hrs,hc,hdv⟩
  rcases lt_or_gt_of_ne hpr with h|h
  · exact mergeThree112 hp hq hr hsp hp2 hpq hrs h hqr hqs
  rw [mul_comm (p*q)]
  exact mergeThree112 hr hsp hp hq hr2 hrs hpq h hps.symm hqs.symm

end Stage112
