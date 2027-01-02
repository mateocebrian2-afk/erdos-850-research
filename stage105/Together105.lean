import Cancel105
import FactorLift105
import FiveGcd105
import Loss105

/-! The integer obtained from the simultaneous rise congruences has
bounded common divisors with the cubic excess and the lower denominator. -/
namespace Stage105
open Stage95 Stage96 Stage98 Stage104
set_option maxHeartbeats 1800000

theorem copRise105 {x y c : ℕ} (hx : 6≤x) (hxy : x<y)
    (hu : upperRad95 y∣y-x)
    (hc : block95 y*c=edge96 x * tail95 y x 3 * form105 (x+1) (y+1)) :
    (tail95 y x 3).gcd c ∣ edge96 x * 5 := by
  have hh (i : ℕ) (hi : i≤2) : (part95 (y+i) (x+i) 3).gcd c ∣ edge96 x*5 := by
    obtain ⟨h,hh,he⟩ := factorLift105 hx hxy hi
    have H := reduced105 (by omega) hc
    rw [he] at H
    have hd : common105 x y i ∣ product105 x y := by
      unfold product105
      interval_cases i
      · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact dvd_mul_left _ _
    exact cancel105 (by omega) hd H
      (fiveGcd105 (by omega) (by omega) ((upperInclusion95 hxy).mpr hu i hi) hh)
  obtain ⟨h1,h2⟩ := pairExcess105 hxy hu
  have combine {a b : ℕ} (hd : a.Coprime b)
      (ha : a.gcd c ∣ edge96 x*5) (hb : b.gcd c ∣ edge96 x*5) :
      (a*b).gcd c ∣ edge96 x*5 := by
    rw [Nat.gcd_comm,hd.gcd_mul,Nat.gcd_comm c a,Nat.gcd_comm c b]
    exact (Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) hd).mul_dvd_of_dvd_of_dvd ha hb
  exact combine h2 (combine h1 (hh 0 (by decide)) (hh 1 (by decide))) (hh 2 (by decide))

theorem commonQuotient105 {x y m : ℕ} (hx : 6≤x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let D := tail95 x y 1
    let S := tail95 y x 3
    let L := Nat.gcd (tail95 y x 1) ((y-x)^2)
    let t := reducedStep96 x y m
    ∃ c : ℕ, 0<c ∧ block95 y*c=edge96 x*S*form105 (x+1) (y+1) ∧
      (5*(x+1)^2-4)*(L*c) ≡ 4*t [MOD D] ∧ D.gcd (L*c) ∣ 4 ∧
      S.gcd c ∣ edge96 x * 5 ∧ (D*S).gcd c ∣ 40 := by
  have hx0 : 0<x := by omega
  have hu : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  obtain ⟨c,hc,he,hf⟩ := quotientLift105 hx0 hxy hm
  have hd := copLoss105 hx0 hxy hm he
  have hs := copRise105 hx hxy hu hf
  refine ⟨c,hc,hf,modLoss105 hx0 hxy hm he,copTotal105 hx0 hxy hm he,hs,?_⟩
  have he2 : edge96 x∣2 := Nat.gcd_dvd_right _ _
  exact (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans
    (mul_dvd_mul hd (hs.trans (mul_dvd_mul he2 (dvd_refl 5))))
end Stage105
