import Parity106
import Growth103

/-! If the center does not lose multiplicity then the left endpoint
cannot be in the interval [1,4], even when the right endpoint loses
multiplicity. -/
namespace Stage106
open Stage98 Stage103
set_option maxHeartbeats 1500000

private theorem rightTwo106 {a p : ℕ} (ha : 1<a)
    (hp : p.Prime) (hx : p∣a*(a+1)+2) (hy : p∣a*(a+1)*a^3+2) :
    p=2 := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ha.le
  rw [hb] at hx hy
  have he : (1+b)*(1+b+1)*(1+b)^3+2 =
      ((1+b)*(1+b+1)+2)*(b^3+3*b^2+b+1)+2*b := by ring
  rw [he] at hy
  have hh := (Nat.dvd_add_right (dvd_mul_of_dvd_left hx _)).mp hy
  have hg : p∣8 := by
    have H := dvd_mul_of_dvd_right hx 2
    rw [show 2*((1+b)*(1+b+1)+2)=(2*b)*(b+3)+8 by ring] at H
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hh _)).mp H
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (n:=3) hg)

theorem leftFour106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hc : x+1∣y+1)
    (hd : x∣y) (hu : y∣x^4) : False := by
  obtain ⟨u,he⟩ := hd
  obtain ⟨v,hv⟩ := hu
  have hp : x^3=v*u := by
    apply Nat.mul_left_cancel hx
    rw [←pow_succ',hv,he]
    ring
  have hu1 : 1<u := Nat.lt_of_mul_lt_mul_left (show x*1<x*u by omega)
  have hc' : x ≡ y [MOD x+1] :=
    Nat.ModEq.add_right_cancel' 1 ((dvd_refl _).modEq_zero_nat.trans hc.modEq_zero_nat.symm)
  have hm : u ≡ 1 [MOD x+1] := by
    have hco : (x+1).Coprime x :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).symm
    apply Nat.ModEq.cancel_left_of_coprime hco.gcd_eq_one
    rw [mul_one,←he]
    exact hc'.symm
  have hv' : x+1∣v+1 := by
    have hh : x+1 ∣ v*u+1 := by
      rw [←hp]
      refine ⟨x^2+1-x,?_⟩
      rw [Nat.mul_sub]
      apply Nat.eq_sub_of_add_eq
      ring
    have ht := ((((hm.mul_left v).add_right 1).dvd_iff (dvd_refl _)).mp hh)
    rwa [mul_one] at ht
  have hnov : x≠v := by
    intro h
    rw [←h] at hp
    have h' : x^2=u := Nat.mul_left_cancel hx (by rw [←pow_succ']; exact hp)
    rw [←h',←pow_succ'] at he
    exact rankTwo98 hx hxy hs (by decide : 0≤2) (by decide : 0<3) (by decide : 0<1)
      (by simpa using he.symm)
  have hgt : x<v := lt_of_le_of_ne (by have := Nat.le_of_dvd (by omega : 0<v+1) hv'; omega) hnov
  obtain ⟨a,ha,ha',_,hu'⟩ := cubeFactors106 hx hgt hu1 hp hv'
  obtain ⟨p,q,hp,hq,hn,hpx,hqx⟩ := twoPrimes98 hx hxy hs (by decide : 2≤2)
  have aux {r : ℕ} (hr : r.Prime) (hrx : r∣x+2) : r=2 := by
    have hry := (hs 2 (by decide) r hr).mp hrx
    rw [he,hu',ha'] at hry
    rw [ha'] at hrx
    exact rightTwo106 ha hr hrx hry
  exact hn ((aux hp hpx).trans (aux hq hqx).symm)

end Stage106
