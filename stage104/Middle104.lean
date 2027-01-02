import Spread104

/-! The two cost inequalities in the middle range give an absolute
bound on the smaller start, well inside the finite sieve. -/
namespace Stage104
open Stage95 Stage96
set_option maxHeartbeats 1500000

theorem middleSharp104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hd : (tail95 x y 1)^2 * tail95 y x 3 ≤ 64*(y+1))
    (hu : (tail95 y x 3)^7 ≤ (y+1)^3) : x < 13063 := by
  let Y := y+1
  let S := tail95 y x 3
  let D := tail95 x y 1
  let C : ℕ := 648^2*64
  have hY : 0<Y := Nat.succ_pos _
  have hs : 0<S := tailPos95 (by omega) _ _
  have hc : Y^3 < C*S^5 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=Y)
    calc
      _ = (Y^2)^2 := by ring
      _ < (648*D*S^3)^2 := Nat.pow_lt_pow_left (size104 hx hxy hm) (by decide)
      _ = 648^2*(D^2*S)*S^5 := by ring
      _ ≤ 648^2*(64*Y)*S^5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
      _ = _ := by unfold C; ring
  have ht : S^2<C := by
    apply Nat.lt_of_mul_lt_mul_right (a:=S^5)
    rw [←pow_add]
    exact hu.trans_lt hc
  have hx3 : x^3 ≤ 2*D*Y := by
    have hg := Nat.le_of_dvd (show 0<2*(y-x) by omega) (massGap95 hxy)
    calc
      _ ≤ block95 x := by unfold block95; nlinarith
      _ = D*mass95 x y := (splitGap95 x y).symm
      _ ≤ D*(2*Y) := Nat.mul_le_mul_left _ (by unfold Y; omega)
      _ = _ := by ring
  have hv : x^6<256*C^3 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=S)
    calc
      _ = (x^3)^2*S := by ring
      _ ≤ (2*D*Y)^2*S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx3 2)
      _ = 4*(D^2*S)*Y^2 := by ring
      _ ≤ 4*(64*Y)*Y^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
      _ = 256*Y^3 := by ring
      _ < 256*(C*S^5) := Nat.mul_lt_mul_of_pos_left hc (by decide)
      _ = 256*C*(S^2)^2*S := by ring
      _ ≤ 256*C*C^2*S := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht.le 2))
      _ = _ := by ring
  exact (Nat.pow_lt_pow_iff_left (by decide : 6≠0)).mp
    (hv.trans_le (by unfold C; decide))

theorem middle104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hd : (tail95 x y 1)^2 * tail95 y x 3 ≤ 64*(y+1))
    (hu : (tail95 y x 3)^7 ≤ (y+1)^3) : x < 7573500 := by
  exact (middleSharp104 hx hxy hm hd hu).trans (by decide)
end Stage104
