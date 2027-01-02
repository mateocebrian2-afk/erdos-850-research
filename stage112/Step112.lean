import Supports112

/-! No freedom to introduce extra primes in the reduced denominators. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

theorem gcd112 {u v : ℕ} (hc : u.Coprime v) :
    (u-v+(v-u)).gcd (2*u+v) ∣ 3 := by
  let g := (u-v+(v-u)).gcd (2*u+v)
  have he : g∣2*u+v := Nat.gcd_dvd_right _ _
  have hd : g∣u-v+(v-u) := Nat.gcd_dvd_left _ _
  have hg : g.Coprime u := by
    apply Nat.coprime_of_dvd
    intro p hp hpg hpu
    have hpv := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpu 2)).mp (hpg.trans he)
    have := Nat.dvd_gcd hpu hpv
    rw [hc.gcd_eq_one] at this
    exact hp.not_dvd_one this
  apply hg.dvd_of_dvd_mul_right
  rcases le_total u v with h|h
  · have := Nat.dvd_sub he hd
    rwa [show 2*u+v-(u-v+(v-u))=3*u by omega] at this
  have := dvd_add he hd
  rwa [show 2*u+v+(u-v+(v-u))=3*u by omega] at this

theorem denom112 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    let D := den112 x y 0 * den112 x y 1 * den112 x y 2
    v=D ∨ v=2*D := by
  intro D
  have d0 := (row112 hx hxy hs hu hv hc he (i:=0) (by decide)).2.2.2.2.2.1
  have d1 := (row112 hx hxy hs hu hv hc he (i:=1) (by decide)).2.2.2.2.2.1
  have d2 := (row112 hx hxy hs hu hv hc he (i:=2) (by decide)).2.2.2.2.2.1
  have h01 := (separate112 hx hxy hs (i:=0) (j:=1) (by decide) (by decide) (by decide)).2
  have h02 := (separate112 hx hxy hs (i:=0) (j:=2) (by decide) (by decide) (by decide)).2
  have h12 := (separate112 hx hxy hs (i:=1) (j:=2) (by decide) (by decide) (by decide)).2
  have hDv : D∣v := (h02.mul_left h12).mul_dvd_of_dvd_of_dvd
    (h01.mul_dvd_of_dvd_of_dvd d0 d1) d2
  have hm : 0<mass95 x y := by
    unfold mass95
    exact Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx)
      (Nat.gcd_pos_of_pos_left _ (by omega))) (Nat.gcd_pos_of_pos_left _ (by omega))
  obtain ⟨m,hem⟩ := massGap95 hxy
  have h : v*m=2*D*u := by
    apply Nat.mul_left_cancel hm
    have hh : D*mass95 x y=block95 x := splitGap95 x y
    linarith only [congrArg (fun z => v*z) hem,congrArg (fun z => 2*z) he,
      congrArg (fun z => 2*u*z) hh]
  have hdv : v∣2*D := hc.symm.dvd_of_dvd_mul_right ⟨m,h.symm⟩
  obtain ⟨k,hk⟩ := hDv
  have hD : 0<D := Nat.pos_of_mul_pos_right (b:=k) (by omega)
  have hk2 : k∣2 := by
    rw [hk,mul_comm 2] at hdv
    exact Nat.dvd_of_mul_dvd_mul_left hD hdv
  rcases (Nat.dvd_prime Nat.prime_two).mp hk2 with h|h <;> rw [hk,h] <;> omega

end Stage112
