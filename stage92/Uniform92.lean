import Integer92
import UniformGap92
import Convex91

namespace Stage92
open Stage90 Stage91
set_option maxHeartbeats 1500000

private theorem multipleUniform {X Y E D : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (hu : D*Y < 7573500*X*E^3)
    (hl : 4*(11*1893375*X*Y^3)*X*E^3 < D*(X*Y^3*(11*Y+12*X)+(8*Y^3+4*X^9)))
    (hr : D*(11*Y+12*X) < 4*(11*1893375)*X*E^3) :
    Y^4*X.gcd Y < 7573500*(8*Y^3+4*X^9)*E^3 := by
  let L := 4*(11*1893375)*X*E^3 - D*(11*Y+12*X)
  have hL : 0 < L := Nat.sub_pos_of_lt hr
  have heq : L+D*(11*Y+12*X) = 4*(11*1893375)*X*E^3 := Nat.sub_add_cancel hr.le
  have hd : X.gcd Y ∣ L := by
    have hg := Nat.gcd_dvd_left X Y
    have hg' := Nat.gcd_dvd_right X Y
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hg _) _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hg' _) (dvd_mul_of_dvd_right hg _)) _)
  have hsmall : X*Y^3*L < (8*Y^3+4*X^9)*D := by
    linarith only [hl, congrArg (fun t : ℕ => X*Y^3*t) heq]
  apply lt_of_mul_lt_mul_left _ hX.le
  calc
    X*(Y^4*X.gcd Y) ≤ X*(Y^4*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd hL hd))
    _ = Y*(X*Y^3*L) := by ring
    _ < Y*((8*Y^3+4*X^9)*D) := Nat.mul_lt_mul_of_pos_left hsmall hY
    _ = (8*Y^3+4*X^9)*(D*Y) := by ring
    _ < (8*Y^3+4*X^9)*(7573500*X*E^3) := Nat.mul_lt_mul_of_pos_left hu (by positivity)
    _ = X*(7573500*(8*Y^3+4*X^9)*E^3) := by ring

/-- Uniform height estimate with a central divisor throughout the region
    at or above the square. -/
theorem uniform92 {x y : ℕ} (hx : 4 ≤ x+1) (hxy : x < y) (hy : (x+1)^2 ≤ y+1)
    (hp : 2∣y → 2∣x) : (y+1)^4*(x+1).gcd (y+1) <
      7573500*(8*(y+1)^3+4*(x+1)^9)*(excess90 x y)^3 := by
  obtain ⟨he,H⟩ := common91 (x:=x) (y:=y) (by omega)
  have hx' : (4:ℤ) ≤ x+1 := by omega
  have hy' : ((x:ℤ)+1)^2 ≤ y+1 := by exact_mod_cast hy
  obtain ⟨hl,hu⟩ := uniformGap92 hx' hy'
  rw [show (y:ℤ)+1-1=y by ring, show (y:ℤ)+1+1=y+2 by ring] at hl hu
  obtain ⟨D,h₁,h₂,h₃⟩ := integer92 (by omega : 0 < x) hy he H hp
    (11*1893375*(x+1)*(y+1)^3)
    ((x+1)*(y+1)^3*(11*(y+1)+12*(x+1))+(8*(y+1)^3+4*(x+1)^9))
    (by push_cast; linarith only [hu]) (11*1893375) (11*(y+1)+12*(x+1))
    (by push_cast; linarith only [hl])
  exact multipleUniform (Nat.succ_pos x) (Nat.succ_pos y) h₁ h₂ h₃

end Stage92
#print axioms Stage92.uniform92
