import Integer92
import Gap92
import Convex91

namespace Stage92
open Stage90 Stage91
set_option maxHeartbeats 1500000

private theorem multipleGap {X Y E D : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (hu : D*Y < 7573500*X*E^3)
    (hl : 4*(11*1893375*X)*X*E^3 < D*(X*(11*Y+12*X)+6))
    (hr : D*(11*Y+12*X) < 4*(11*1893375)*X*E^3) :
    Y*X.gcd Y < 45441000*E^3 := by
  let L := 4*(11*1893375)*X*E^3 - D*(11*Y+12*X)
  have hL : 0 < L := Nat.sub_pos_of_lt hr
  have heq : L+D*(11*Y+12*X) = 4*(11*1893375)*X*E^3 := Nat.sub_add_cancel hr.le
  have hd : X.gcd Y ∣ L := by
    have hg := Nat.gcd_dvd_left X Y
    have hg' := Nat.gcd_dvd_right X Y
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hg _) _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hg' _) (dvd_mul_of_dvd_right hg _)) _)
  have hsmall : X*L < 6*D := by
    linarith only [hl, congrArg (fun t : ℕ => X*t) heq]
  apply lt_of_mul_lt_mul_left _ hX.le
  calc
    X*(Y*X.gcd Y) ≤ X*(Y*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd hL hd))
    _ = Y*(X*L) := by ring
    _ < Y*(6*D) := Nat.mul_lt_mul_of_pos_left hsmall hY
    _ = 6*(D*Y) := by ring
    _ < 6*(7573500*X*E^3) := Nat.mul_lt_mul_of_pos_left hu (by decide)
    _ = X*(45441000*E^3) := by ring

/-- At or above the cube the positive remainder is divisible by
    the common divisor of the two central terms. -/
theorem cubic92 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hy : (x+1)^3 ≤ y+1)
    (hp : 2∣y → 2∣x) : (y+1)*(x+1).gcd (y+1) < 45441000*(excess90 x y)^3 := by
  obtain ⟨he,H⟩ := common91 (x:=x) (hx.trans hxy)
  have hY : (x+1)^2 ≤ y+1 := (Nat.pow_le_pow_right (by omega : 0 < x+1) (by decide : 2 ≤ 3)).trans hy
  have hx' : (2:ℤ) ≤ x+1 := by omega
  have hy' : ((x:ℤ)+1)^3 ≤ y+1 := by exact_mod_cast hy
  obtain ⟨hl,hu⟩ := gap92 hx' hy'
  rw [show (y:ℤ)+1-1=y by ring, show (y:ℤ)+1+1=y+2 by ring] at hl hu
  obtain ⟨D,h₁,h₂,h₃⟩ := integer92 hx hY he H hp
    (11*1893375*(x+1)) ((x+1)*(11*(y+1)+12*(x+1))+6)
    (by push_cast; linarith only [hu]) (11*1893375) (11*(y+1)+12*(x+1))
    (by push_cast; linarith only [hl])
  exact multipleGap (Nat.succ_pos x) (Nat.succ_pos y) h₁ h₂ h₃

end Stage92
#print axioms Stage92.cubic92
