import All104
import Shift104
import Even104

/-! A single rising prime and a single nonzero cofactor work
simultaneously for the full reduced center denominator. -/
namespace Stage104
open Stage95 Stage96 Stage98
set_option maxHeartbeats 1500000

theorem coupling104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hd : x+1∣(y+1)^2) :
    let t := reducedStep96 x y m
    let s := scale96 x y
    ∃ i p : ℕ, (i=0 ∨ i=2) ∧ p.Prime ∧ p∣x+i ∧
      3*(x+i).factorization p < (y+i).factorization p ∧
      let P := p^((x+i).factorization p)
      let e := (y+i).factorization p - 3*(x+i).factorization p
      ∃ v : ℤ, v≠0 ∧ (P:ℤ)^2*v=linear104 s t (y-x) i ∧
        (P:ℤ)^2*v ≡ 2*t [ZMOD (loss104 x y : ℤ)] ∧
        v ≡ -(t:ℤ)*(((y-x)/P:ℕ):ℤ)^2 [ZMOD (p:ℤ)^e] ∧
        P^2*v.natAbs ≤ s+2*t+3*t*(y-x) := by
  have hu : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  obtain ⟨i,p,hi,hp,hpx,hr⟩ := forcedEndpoint104 hx hxy hu hd
  obtain ⟨v,hv,he,hc,hv',hb⟩ := highLift104 hx hxy hm hi hp hr
  have ha : part95 (x+1) (y+1) 2=1 := by
    rw [part95,Nat.gcd_eq_left hd,Nat.div_self (by omega)]
  have hh := localCollapse95 (x:=x+1) (y:=y+1) (δ:=y-x) (by omega) (by omega)
    (Or.inl (by omega)) 1
  rw [ha,one_mul,pow_one] at hh
  have hL : loss104 x y ∣ y-x := (Nat.gcd_eq_left_iff_dvd.mp hh)
  have hD : loss104 x y ∣ tail95 x y 1 :=
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hh' : loss104 x y ∣ dropMod104 x y := Nat.dvd_gcd hD hL
  exact ⟨i,p,hi,hp,hpx,hr,v,hv,he,Int.ModEq.of_dvd (Int.ofNat_dvd.mpr hh') hc,hv',hb⟩
end Stage104
