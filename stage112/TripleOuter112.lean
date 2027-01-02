import DataOuter112

/-! If 3 divides one endpoint, three different primes at least five
at the other two positions force a large reduced numerator there. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2400000

private theorem lowOuter112 {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (hp3 : p≠3) :
    p=5 ∨ 7≤p := by
  have := hp.two_le
  have h4 : p≠4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hp
  have h6 : p≠6 := by rintro rfl;exact (by decide : ¬Nat.Prime 6) hp
  omega

private theorem productOuter112 {n p q r : ℕ} (hn : 0<n)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (h1 : p∣n ∧ (p=5 ∨ 7≤p)) (h2 : q∣n ∧ (q=5 ∨ 7≤q))
    (h3 : r∣n ∧ (r=5 ∨ 7≤r)) : 245≤n := by
  have hd := ((Nat.coprime_primes hp hr).mpr hpr).mul_left ((Nat.coprime_primes hq hr).mpr hqr)
  have he := Nat.le_of_dvd hn (hd.mul_dvd_of_dvd_of_dvd
    (((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd h1.1 h2.1) h3.1)
  apply le_trans _ he
  rcases (show (5≤p ∧ 7≤q ∧ 7≤r) ∨ (7≤p ∧ 5≤q ∧ 7≤r) ∨
      (7≤p ∧ 7≤q ∧ 5≤r) by omega)
    with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩ <;>
      exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc

theorem tripleOuter112 {x y i c k : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i=0 ∨ i=2)
    (hc : 0<c) (h3 : 3∣x+i) (hk : c*(x+i)=(y+i)*k) : 245≤c-k := by
  have hlt : k<c := Nat.lt_of_mul_lt_mul_left (show (y+i)*k<(y+i)*c by
    rw [←hk,mul_comm c]; exact Nat.mul_lt_mul_of_pos_right (by omega) hc)
  let j := 2-i
  have hj : j=0 ∨ j=2 := by unfold j;omega
  have hij : i≠j := by unfold j;omega
  have sub (l p : ℕ) (hl : l≤2) (hl' : i≠l) (hp : p.Prime)
      (hp2 : p≠2) (hpx : p∣x+l) : p∣c-k ∧ (p=5 ∨ 7≤p) := by
    have hqn : ¬p∣x+i := fun h =>
      hp2 (shared106 (by omega : i≤2) hl hl' hp h hpx).1
    have hp3 : p≠3 := by rintro rfl;exact hqn h3
    have hdq : p∣y-x := by
      rw [show y-x=y+l-(x+l) by omega]
      exact Nat.dvd_sub ((hs l hl p hp).mp hpx) hpx
    have hh : p∣(c-k)*(x+i) := by
      have h := congrArg (fun z => z*k) (show y+i=y-x+(x+i) by omega)
      have ht : (c-k)*(x+i)=(y-x)*k := by
        rw [Nat.sub_mul]
        have he' : c*(x+i)=(y-x)*k+k*(x+i) := by linarith only [hk,h]
        omega
      rw [ht]
      exact dvd_mul_of_dvd_left hdq _
    exact ⟨(hp.dvd_mul.mp hh).resolve_right hqn,lowOuter112 hp hp2 hp3⟩
  have two (l : ℕ) (hl : l≤2) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+l ∧ q∣x+l ∧ p≠2 := by
    obtain ⟨p,q,hp,hq,hpq,hpx,hqx⟩ := twoPrimes98 hx hxy hs hl
    by_cases h : p=2
    · exact ⟨q,p,hq,hp,hpq.symm,hqx,hpx,by omega⟩
    exact ⟨p,q,hp,hq,hpq,hpx,hqx,h⟩
  obtain ⟨p,q,hp,hq,hpq,hpx,hqx,hp2⟩ := two 1 (by decide)
  obtain ⟨r,s,hr,hs',hrs,hrx,hsx,hr2⟩ := two j (by omega)
  have ne {a b : ℕ} (ha : a.Prime) (ha' : a∣x+1) (hb : b∣x+j) : a≠b := by
    rintro rfl
    have := (shared106 (by decide : 1≤2) (by omega : j≤2) (by omega) ha ha' hb).2
    omega
  have hp' := sub 1 p (by decide) (by omega) hp hp2 hpx
  have hr' := sub j r (by omega) hij hr hr2 hrx
  by_cases hq2 : q=2
  · have hs2 : s≠2 := by have := ne hq hqx hsx;omega
    exact productOuter112 (by omega) hp hr hs' (ne hp hpx hrx) (ne hp hpx hsx) hrs
      hp' hr' (sub j s (by omega) hij hs' hs2 hsx)
  exact productOuter112 (by omega) hp hq hr hpq (ne hp hpx hrx) (ne hq hqx hrx)
    hp' (sub 1 q (by decide) (by omega) hq hq2 hqx) hr'

end Stage112
