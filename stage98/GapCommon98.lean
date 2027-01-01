import GapDet98

namespace Stage98
open Stage95 Stage96 Stage97
set_option maxHeartbeats 1500000

theorem detCommon98 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    Nat.gcd (adjacent98 x y) (adjacent98 (x+1) (y+1)) = reducedStep96 x y m := by
  have h1 : localStep97 (x+1) (y+1) 0 = localStep97 x y 1 := rfl
  have h2 : localStep97 (x+1) (y+1) 1 = localStep97 x y 2 := rfl
  rw [←detGcd98 hx,←detGcd98 (by omega : 0<x+1),h1,h2,←commonStep97 hx hxy hm]
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    exact ⟨⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _),
      (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)⟩,
      (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)⟩
  refine Nat.dvd_gcd (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_)
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)

theorem detEnds98 {x y m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    edge96 x * adjacent98 x y = reducedStep96 x y m * Nat.gcd (x+2) (y+2) ∧
    edge96 x * adjacent98 (x+1) (y+1) = reducedStep96 x y m * Nat.gcd x y := by
  have he := scaleEq96 hx hxy hm
  rw [←splitGap95 x y,scale96,mul_comm (edge96 x),mul_assoc,
      mul_left_comm (reducedStep96 x y m)] at he
  have hh := Nat.mul_left_cancel (tailPos95 hx y 1) he
  have a := Nat.gcd_pos_of_pos_left y hx
  have b := Nat.gcd_pos_of_pos_left (y+1) (by omega : 0<x+1)
  have c := Nat.gcd_pos_of_pos_left (y+2) (by omega : 0<x+2)
  unfold mass95 at hh
  constructor
  · apply Nat.mul_right_cancel (Nat.mul_pos a b)
    rw [mul_assoc,gapDet98,hh]
    ring
  apply Nat.mul_right_cancel (Nat.mul_pos b c)
  have h2 := gapDet98 (x+1) (y+1)
  rw [show x+1+1=x+2 by rfl,show y+1+1=y+2 by rfl,show y+1-(x+1)=y-x by omega] at h2
  rw [mul_assoc,h2,hh]
  ring

theorem detProduct98 {x y m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    edge96 x * adjacent98 x y * adjacent98 (x+1) (y+1) =
      reducedStep96 x y m * localStep97 x y 1 := by
  have h := (stepDet98 (y:=y+1) (by omega : 0<x+1)).1
  change localStep97 x y 1 = adjacent98 (x+1) (y+1)*Nat.gcd (x+2) (y+2) at h
  rw [(detEnds98 hx hxy hm).1,h]
  ring

theorem detRecover98 {x y m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    Nat.gcd (x+2) (edge96 x*adjacent98 x y) = Nat.gcd (x+2) (y+2) := by
  have hd : edge96 x*adjacent98 x y∣y-x := by
    rw [←gapDet98 x y,mul_comm (edge96 x)]
    have he : edge96 x∣Nat.gcd x y := by
      have h := upperRadMod96 (hx.trans hxy)
      have hd : 2∣y-x := by rw [hm]; exact dvd_mul_of_dvd_right (by omega : 2∣upperRad95 y) _
      have h1 : edge96 x∣x := Nat.gcd_dvd_left _ _
      have h2 : edge96 x∣2 := Nat.gcd_dvd_right _ _
      exact Nat.dvd_gcd h1 (by rw [show y=x+(y-x) by omega]; exact dvd_add h1 (h2.trans hd))
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left he _)
  apply Nat.dvd_antisymm
  · have h := (Nat.gcd_dvd_right (x+2) _).trans hd
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (by
      rw [show y+2=x+2+(y-x) by omega]; exact dvd_add (Nat.gcd_dvd_left _ _) h)
  rw [(detEnds98 hx hxy hm).1]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_left _ _)

end Stage98
