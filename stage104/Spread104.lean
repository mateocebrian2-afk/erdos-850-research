import All104

/-! A rational interval of length three. All powers below are natural powers. -/
namespace Stage104
open Stage95 Stage96 Stage98
set_option maxHeartbeats 1800000

theorem size104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    (y+1)^2 < 648 * tail95 x y 1 * (tail95 y x 3)^3 := by
  let X := x+1
  let Y := y+1
  let S := tail95 y x 3
  let D := tail95 x y 1
  have hD : 0<D := tailPos95 hx _ _
  have hY : 0<Y := by unfold Y; omega
  have hP : block95 x ≤ 2*D*Y := by
    have hu := Nat.le_of_dvd (show 0<2*(y-x) by omega) (massGap95 hxy)
    rw [←splitGap95 x y]
    calc
      _ ≤ D*(2*(y-x)) := Nat.mul_le_mul_left _ hu
      _ ≤ D*(2*Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold Y; omega))
      _ = _ := by ring
  have hx3 : X^3 ≤ 3*D*Y := by
    have hh : 2*X^3 ≤ 3*block95 x := by
      unfold X block95
      nlinarith [show 1≤x^2 by exact Nat.one_le_pow _ _ hx]
    nlinarith only [hh,hP]
  have hyx : Y<6*S*X := by
    have hc := (centerCost104 hx hxy hm 1).2
    have he : edge96 x ≤ 2 := Nat.gcd_le_right _ (by decide)
    apply lt_of_le_of_lt (Nat.le_mul_of_pos_left Y (Nat.succ_pos _)) hc |>.trans_le
    exact Nat.mul_le_mul_right _ (by
      change 3*(edge96 x*S) ≤ 6*S
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega))
  apply Nat.lt_of_mul_lt_mul_right (a:=Y)
  calc
    Y^2*Y = Y^3 := by ring
    _ < (6*S*X)^3 := Nat.pow_lt_pow_left hyx (by decide)
    _ = (6*S)^3*X^3 := mul_pow _ _ _
    _ ≤ (6*S)^3*(3*D*Y) := Nat.mul_le_mul_left _ hx3
    _ = 648*D*S^3*Y := by ring

theorem spreadBound104 {Y D S H n r : ℕ} (hn : 0<n) (hr : 3*n≤r)
    (hH : 30≤H) (hc : H^2 < 8*S) (hd : D^n * H^n ≤ H^r)
    (hu : S^r ≤ Y^n) (hs : Y^2 < 648*D*S^3) : False := by
  have hH' : 0<H := by omega
  have hS : 113≤S := by nlinarith
  have h4 : H^4 ≤ S^3 := by
    have h1 := Nat.pow_le_pow_left hc.le 2
    have h2 := Nat.mul_le_mul_right (S^2) (show 64≤S by omega)
    nlinarith only [h1,h2]
  have hl : S^3 ≤ Y := by
    apply (Nat.pow_le_pow_iff_left hn.ne').mp
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by omega) hr).trans hu
  have hv : D^4*S^3 ≤ Y^3 := by
    have hb : D^n ≤ H^(r-n) := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hH' n)
      rw [←pow_add,Nat.sub_add_cancel (by omega : n≤r)]
      exact hd
    apply (Nat.pow_le_pow_iff_left hn.ne').mp
    calc
      _ = (D^n)^4*(S^n)^3 := by rw [mul_pow,pow_right_comm D,pow_right_comm S]
      _ ≤ (H^(r-n))^4*(S^n)^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
      _ = (H^4)^(r-n)*(S^n)^3 := by rw [pow_right_comm H]
      _ ≤ (S^3)^(r-n)*(S^n)^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h4 _)
      _ = (S^r)^3 := by rw [pow_right_comm S,←mul_pow,←pow_add,Nat.sub_add_cancel (by omega : n≤r)]
      _ ≤ (Y^n)^3 := Nat.pow_le_pow_left hu _
      _ = _ := pow_right_comm _ _ _
  have hy' : 648^2 ≤ Y := (by decide : 648^2 ≤ 113^3).trans ((Nat.pow_le_pow_left hS 3).trans hl)
  apply (Nat.pow_lt_pow_left hs (by decide : 4≠0)).not_ge
  calc
    (648*D*S^3)^4 = (648^2)^2*(D^4*S^3)*(S^3)^3 := by ring
    _ ≤ Y^2*Y^3*Y^3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hy' _) hv)
      (Nat.pow_le_pow_left hl _)
    _ = _ := by ring
end Stage104
