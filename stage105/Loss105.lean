import Lift105

/-! A congruence for the quotient of the three interpolation lifts.
All odd denominator factors are excluded from the quotient. -/
namespace Stage105
open Stage95 Stage96 Stage97
set_option maxHeartbeats 1300000

/-- The factor 5X²−4 sends 5X²−1 to 4 modulo the lower block. -/
theorem modLoss105 {x y m c : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hc : tail95 y x 1*c=tail95 y x 3*lin105 (scale96 x y) (reducedStep96 x y m) (x+1)) :
    let D := tail95 x y 1
    let L := Nat.gcd (tail95 y x 1) ((y-x)^2)
    let t := reducedStep96 x y m
    (5*(x+1)^2-4)*(L*c) ≡ 4*t [MOD D] := by
  let D := tail95 x y 1
  let L := Nat.gcd (tail95 y x 1) ((y-x)^2)
  let t := reducedStep96 x y m
  let s := scale96 x y
  let U := 5*(x+1)^2-4
  let W := 5*(x+1)^2-1
  have he : 2∣y-x := by
    have := upperRadMod96 (hx.trans hxy)
    rw [hm]
    exact dvd_mul_of_dvd_right (by omega : 2∣upperRad95 y) _
  have hn : tail95 y x 3*L=tail95 y x 1 :=
    collapse95 (δ:=y-x) (hx.trans hxy) hx (Or.inr (by omega)) (by omega) 2
  rw [←hn,mul_assoc] at hc
  have hh : L*c=lin105 s t (x+1) :=
    Nat.mul_left_cancel (tailPos95 (hx.trans hxy) x 3) hc
  have hU : U*W=4+25*(x+1)*block95 x := by
    have h1 : U+4=5*(x+1)^2 := Nat.sub_add_cancel (by nlinarith)
    have h2 : W+1=5*(x+1)^2 := Nat.sub_add_cancel (by nlinarith)
    unfold block95
    nlinarith only [congrArg (·*W) h1,congrArg (5*(x+1)^2*·) h2, h2]
  have hs : D∣s := dvd_mul_left _ _
  have hp : D∣block95 x := ⟨_,(splitGap95 x y).symm⟩
  change U*(L*c) ≡ 4*t [MOD D]
  have hv : U*(L*c)=4*t+(U*(s*((x+1)^2+1))+t*(25*(x+1)*block95 x)) := by
    rw [hh]
    change U*(s*((x+1)^2+1)+t*W)=_
    rw [mul_add,mul_left_comm U t,hU]
    ring
  have hz : D ∣ U*(s*((x+1)^2+1))+t*(25*(x+1)*block95 x) :=
    dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hs _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp _) _)
  rw [hv]
  simpa only [add_zero] using hz.modEq_zero_nat.add_left (4*t)

theorem copTotal105 {x y m c : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hc : tail95 y x 1*c=tail95 y x 3*lin105 (scale96 x y) (reducedStep96 x y m) (x+1)) :
    (tail95 x y 1).gcd ((tail95 y x 1).gcd ((y-x)^2)*c) ∣ 4 := by
  let d := (tail95 x y 1).gcd ((tail95 y x 1).gcd ((y-x)^2)*c)
  have hd : d ∣ tail95 x y 1 := Nat.gcd_dvd_left _ _
  have hs : d.Coprime (reducedStep96 x y m) :=
    Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_left hd _) (commonCoprime97 hx hxy hm)
  apply hs.dvd_of_dvd_mul_right
  exact ((modLoss105 hx hxy hm hc).dvd_iff hd).mp
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)

theorem copLoss105 {x y m c : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hc : tail95 y x 1*c=tail95 y x 3*lin105 (scale96 x y) (reducedStep96 x y m) (x+1)) :
    (tail95 x y 1).gcd c ∣ 4 := by
  apply dvd_trans _ (copTotal105 hx hxy hm hc)
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)

end Stage105
