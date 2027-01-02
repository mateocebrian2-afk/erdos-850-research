import Geom104
import Three104

/-! The upward cubic excess and downward quadratic excess at the
center must grow together. Endpoint decreases do not enter. -/
namespace Stage104
open Stage95 Stage96 Stage98 Stage103 Stage97
set_option maxHeartbeats 1500000

def outsideCube104 (x y : ℕ) :=
  part95 y x 3 * part95 (y+2) (x+2) 3

private theorem joinAux104 (u v : ℕ) : u∣part95 u v 3*v^3 := by
  have he : part95 u v 3 * Nat.gcd u (v^3) = u := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  exact (dvd_of_eq he.symm).trans (mul_dvd_mul (dvd_refl _) (Nat.gcd_dvd_right _ _))

theorem joint104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    (x+1)*(reducedStep96 x y m)^3 <
      4*edge96 x*outsideCube104 x y*tail95 y x 3*(part95 (x+1) (y+1) 2)^2 := by
  let E := outsideCube104 x y
  let D := part95 (x+1) (y+1) 2
  let t := reducedStep96 x y m
  let h := central104 x y 1
  let d := loss103 (x+1) (y+1)
  have he : 0<E := Nat.mul_pos (partPos95 (hx.trans hxy) _ _) (partPos95 (by omega) _ _)
  have h0 : y ∣ E*x^3 := (joinAux104 y x).trans
    (mul_dvd_mul (dvd_mul_right _ _) (dvd_refl _))
  have h2 : y+2 ∣ E*(x+2)^3 := (joinAux104 (y+2) (x+2)).trans
    (mul_dvd_mul (dvd_mul_left _ _) (dvd_refl _))
  have ht : 0<t := by
    have hu := upperScaleEq97 hx hxy hm
    have hv : 0<upperScale97 x y := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx)
      (tailPos95 (hx.trans hxy) x 1)
    exact Nat.pos_of_mul_pos_right (b:=block95 y) (by unfold t; rw [←hu]; exact Nat.mul_pos hv (by omega))
  have hf : d=D*h := by
    have hl := localCollapse95 (x:=x+1) (y:=y+1) (δ:=y-x) (by omega) (by omega)
      (Or.inl (by omega)) 1
    rw [pow_one, Nat.gcd_comm (part95 _ _ _)] at hl
    unfold h central104
    rw [pow_one]
    exact (show d=part95 (x+1) (y+1) 1 by rw [part95,pow_one]; rfl).trans hl.symm
  have hg : x+1<4*E*d^2 := (centerLossGeom104 hx hxy he h0 h2).2
  have hc : h^2*t^3 < edge96 x*tail95 y x 3 := (centerCost104 hx hxy hm 1).1
  calc
    _ < 4*E*d^2*t^3 := Nat.mul_lt_mul_of_pos_right hg (pow_pos ht _)
    _ = (4*E*D^2)*(h^2*t^3) := by rw [hf]; ring
    _ ≤ (4*E*D^2)*(edge96 x*tail95 y x 3) := Nat.mul_le_mul_left _ hc.le
    _ = _ := by unfold E D; ring

theorem jointSquare104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    (x+1)*(reducedStep96 x y m)^3 <
      8*(tail95 y x 3*part95 (x+1) (y+1) 2)^2 := by
  have he : edge96 x ≤ 2 := Nat.gcd_le_right _ (by decide)
  have hh : outsideCube104 x y ≤ tail95 y x 3 := by
    unfold outsideCube104 tail95
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (partPos95 (by omega) _ _))
  apply (joint104 hx hxy hm).trans_le
  calc
    _ ≤ 4*2*tail95 y x 3*tail95 y x 3*(part95 (x+1) (y+1) 2)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ he) hh))
    _ = _ := by ring

end Stage104
