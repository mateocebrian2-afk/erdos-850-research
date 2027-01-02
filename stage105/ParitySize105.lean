import All104

/-! When the middle term divides its partner, asymmetric bounds on the
two endpoint gcds force a height above the quadratic threshold. -/
namespace Stage105
open Stage95
set_option maxHeartbeats 1500000

private theorem parityPowers105 {X y g h : ℕ} (hy : 0<y) (hx : 2^40<X^2)
    (ht : y≤X^2) (hm : g*h*X≤2*y) (hu : y^2≤8*g^7) (hv : y≤h^4) : False := by
  have ha : y^15 ≤ 8^4*(g*h)^28 := by
    calc
      _ = (y^2)^4*y^7 := by ring
      _ ≤ (8*g^7)^4*(h^4)^7 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hu 4) (Nat.pow_le_pow_left hv 7)
      _ = _ := by ring
  have hb : 2^40*y^13 < X^28 := by
    calc
      _ < X^2*y^13 := Nat.mul_lt_mul_of_pos_right hx (pow_pos hy _)
      _ ≤ X^2*(X^2)^13 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 13)
      _ = _ := by ring
  apply (Nat.lt_irrefl (y^15 * X^28))
  calc
    _ ≤ 8^4*(g*h)^28*X^28 := Nat.mul_le_mul_right _ ha
    _ = 8^4*(g*h*X)^28 := by rw [mul_pow (g*h) X,mul_assoc]
    _ ≤ 8^4*(2*y)^28 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 28)
    _ = y^15*(2^40*y^13) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hb (pow_pos hy _)

theorem paritySize105 {x y i j : ℕ} (hx : 7573500≤x) (hxy : x<y)
    (hi : i=0 ∨ i=2) (hj : j=0 ∨ j=2) (hne : i≠j) (hc : x+1∣y+1)
    (ht : y+1<(x+1)^2) (hu : (y+i)^2 ≤ 8*((x+i).gcd (y+i))^7)
    (hv : y+j ≤ ((x+j).gcd (y+j))^4) : False := by
  have hx' : 2^40<(x+1)^2 := by
    exact Nat.pow_lt_pow_left (show 2^20<x+1 by omega) (by decide : 2≠0)
  have he : (x+i).gcd (y+i) * (x+j).gcd (y+j) * (x+1) = mass95 x y := by
    unfold mass95
    rw [Nat.gcd_eq_left hc]
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · contradiction
    · simp only [Nat.add_zero]; ring
    · simp only [Nat.add_zero]; ring
    · contradiction
  have hm := Nat.le_of_dvd (show 0<2*(y-x) by omega) (massGap95 hxy)
  rw [←he] at hm
  exact parityPowers105 (by omega : 0<y) hx' (by omega)
    (hm.trans (by omega)) ((Nat.pow_le_pow_left (show y≤y+i by omega) 2).trans hu)
    ((show y≤y+j by omega).trans hv)

end Stage105
