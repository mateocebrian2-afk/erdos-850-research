import Bridge104
import Geom104

/-! No assumption on the size or the number of rises in the center. -/
namespace Stage104
open Stage95 Stage96 Stage98 Stage103
set_option maxHeartbeats 2000000

theorem fourth104 {x y E : ℕ} (hx : 0<x) (hxy : x<y) (hu : upperRad95 y∣y-x)
    (he : 0<E) (h0 : y∣E*x^3) (h2 : y+2∣E*(x+2)^3) :
    let G := (x+1).gcd (y+1)
    let d := loss104 x y
    G^2<6*E ∨ G^4<8*E^3*d^4 := by
  let G := (x+1).gcd (y+1)
  let d := loss104 x y
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd : 0<d := partPos95 (by omega) _ _
  have ex : G*d=x+1 := (reduce98 _ _).1
  rcases centerBridge104 hxy hu he h0 h2 with h|h
  · left
    rw [←ex,mul_pow] at h
    exact Nat.lt_of_mul_lt_mul_right h
  right
  have ht : G^3 < 2*E*(y+1) := (centerGeom104 hx hxy he h0 h2).2
  apply Nat.lt_of_mul_lt_mul_left (a:=G^2)
  calc
    _ = (G^3)^2 := by ring
    _ < (2*E*(y+1))^2 := Nat.pow_lt_pow_left ht (by decide)
    _ = (2*E)^2*(y+1)^2 := by ring
    _ < (2*E)^2*(2*E*(x+1)^2*d^2) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := by rw [←ex]; unfold d; ring

theorem gainDiv104 {x y L : ℕ} (hxy : x<y)
    (hl : L∣(x+1).gcd (y+1)) (hc : L.Coprime (loss104 x y)) :
    L*loss104 x y ∣ ((x+1).gcd (y+1)) * part95 (x+1) (y+1) 2 := by
  let G := (x+1).gcd (y+1)
  let d := loss104 x y
  let n := gain104 x y
  let A := part95 (x+1) (y+1) 2
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ (by omega)
  have ex : G*d=x+1 := (reduce98 _ _).1
  have ey : G*n=y+1 := (reduce98 _ _).2
  have h1 : x+1 ∣ (y+1)^2*A := by
    have hh := mul_dvd_mul (Nat.gcd_dvd_right (x+1) ((y+1)^2)) (dvd_refl A)
    rw [show (x+1).gcd ((y+1)^2)*A=x+1 from Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hh
    exact hh
  have h2 : d ∣ G*A := by
    have hd : d.Coprime n := (reducedPos98 (by omega : 0<x+1) (by omega : x+1<y+1)).2.2
    apply (hd.pow_right 2).dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    rw [ex,show G*(n^2*(G*A))=(G*n)^2*A by ring,ey]
    exact h1
  exact hc.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hl _) h2


theorem compare104 {x y E L : ℕ} (hx : 0<x) (hxy : x<y) (hu : upperRad95 y∣y-x)
    (he : 0<E) (h0 : y∣E*x^3) (h2 : y+2∣E*(x+2)^3)
    (hl : L∣(x+1).gcd (y+1)) (hc : L.Coprime (loss104 x y)) :
    ((x+1).gcd (y+1))^2<6*E ∨ L^4 < 8*E^3*(part95 (x+1) (y+1) 2)^4 := by
  let G := (x+1).gcd (y+1)
  let d := loss104 x y
  let A := part95 (x+1) (y+1) 2
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ (by omega)
  have ha : 0<A := partPos95 (by omega) _ _
  have hv : L*d≤G*A := Nat.le_of_dvd (Nat.mul_pos hg ha) (gainDiv104 hxy hl hc)
  rcases fourth104 hx hxy hu he h0 h2 with h|h
  · exact Or.inl h
  right
  apply Nat.lt_of_mul_lt_mul_right (a:=d^4)
  calc
    _ = (L*d)^4 := (mul_pow _ _ _).symm
    _ ≤ (G*A)^4 := Nat.pow_le_pow_left hv _
    _ = G^4*A^4 := mul_pow _ _ _
    _ < 8*E^3*d^4*A^4 := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by unfold A; ring

theorem noBothEndpoints104 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y∣y-x) (hd : x+1∣(y+1)^2)
    (h0 : y∣x^3) (h2 : y+2∣(x+2)^3) : False := by
  let G := (x+1).gcd (y+1)
  let d := loss104 x y
  let n := gain104 x y
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ (by omega)
  have ex : G*d=x+1 := (reduce98 _ _).1
  have ey : G*n=y+1 := (reduce98 _ _).2
  have hh := (upperInclusion95 hxy).mpr hu
  obtain ⟨hd',hn,hc⟩ := reducedPos98 (by omega : 0<x+1) (by omega : x+1<y+1)
  change 0<d at hd'
  change d<n at hn
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
  have hpY : p∣y+1 := by rw [←ey]; exact dvd_mul_of_dvd_right hpn _
  have hpg : p∣G := Nat.dvd_gcd (hh 1 (by decide) p hp hpY) hpY
  have hpd : p.Coprime d := Nat.Coprime.of_dvd_left hpn hc.symm
  have hA : part95 (x+1) (y+1) 2 = 1 := by
    rw [part95,Nat.gcd_eq_left hd,Nat.div_self (by omega)]
  have hp2 := hp.two_le
  rcases compare104 hx hxy hu (by decide : 0<1) (by simpa) (by simpa) hpg hpd with h|h
  · change G^2<6*1 at h
    have hl := Nat.le_of_dvd hg hpg
    have hw := gainDiv104 hxy hpg hpd
    rw [hA,mul_one] at hw
    have hv : p*d≤G := Nat.le_of_dvd hg hw
    have hg2 : G=2 := by nlinarith
    have hd1 : d=1 := by nlinarith
    rw [hg2,hd1] at ex
    obtain ⟨q,hq,hqy⟩ := Nat.exists_prime_and_dvd (show y≠1 by omega)
    have hqx : q∣x := hh 0 (by decide) q hq hqy
    exact hq.not_dvd_one (by rwa [show x=1 by omega] at hqx)
  rw [hA] at h
  have := Nat.pow_le_pow_left hp2 4
  omega
end Stage104
