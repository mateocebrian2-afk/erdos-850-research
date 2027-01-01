import ScaleCommon97

/-! Adjacent determinants reconstruct the common gap and the three gcds. -/
namespace Stage98
open Stage95 Stage96 Stage97
set_option maxHeartbeats 1500000

def det98 (n d u v : ℕ) := n*v-u*d

def adjacent98 (x y : ℕ) :=
  det98 (part95 y x 1) (part95 x y 1)
    (part95 (y+1) (x+1) 1) (part95 (x+1) (y+1) 1)

theorem reduce98 (a b : ℕ) :
    Nat.gcd a b * part95 a b 1 = a ∧ Nat.gcd a b * part95 b a 1 = b := by
  unfold part95
  rw [pow_one,pow_one,Nat.gcd_comm b a,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact ⟨rfl,rfl⟩

theorem reducedPos98 {a b : ℕ} (ha : 0<a) (hab : a<b) :
    0<part95 a b 1 ∧ part95 a b 1 < part95 b a 1 ∧
    (part95 a b 1).Coprime (part95 b a 1) := by
  obtain ⟨h1,h2⟩ := reduce98 a b
  refine ⟨partPos95 ha _ _,Nat.lt_of_mul_lt_mul_left (a:=Nat.gcd a b) ?_,?_⟩
  · rwa [h1,h2]
  unfold part95
  rw [pow_one,pow_one,Nat.gcd_comm b a]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ ha)

theorem gapDet98 (x y : ℕ) :
    adjacent98 x y * (Nat.gcd x y * Nat.gcd (x+1) (y+1)) = y-x := by
  obtain ⟨h0,l0⟩ := reduce98 x y
  obtain ⟨h1,l1⟩ := reduce98 (x+1) (y+1)
  unfold adjacent98 det98
  rw [Nat.sub_mul,mul_comm (part95 y x 1 * _),mul_mul_mul_comm,l0,h1,
    mul_comm (part95 (y+1) (x+1) 1 * _),mul_comm (part95 (y+1) (x+1) 1),
    mul_mul_mul_comm,h0,l1]
  rw [mul_add,mul_add,mul_one,mul_one,mul_comm y x]
  omega

theorem stepDet98 {x y : ℕ} (hx : 0<x) :
    localStep97 x y 0 = adjacent98 x y * Nat.gcd (x+1) (y+1) ∧
    localStep97 x y 1 = adjacent98 x y * Nat.gcd x y := by
  obtain ⟨h0,l0⟩ := reduce98 x y
  obtain ⟨h1,l1⟩ := reduce98 (x+1) (y+1)
  constructor
  · apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left y hx)
    rw [localStep97,add_zero,add_zero,Nat.mul_sub,l0,h0,mul_left_comm,gapDet98]
  apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left (y+1) (by omega : 0<x+1))
  rw [localStep97,Nat.mul_sub,l1,h1,mul_left_comm,mul_comm (Nat.gcd (x+1) (y+1)),gapDet98]
  omega

theorem detPositive98 {x y : ℕ} (hxy : x<y) : 0<adjacent98 x y :=
  Nat.pos_of_mul_pos_right (show 0<adjacent98 x y * (Nat.gcd x y * Nat.gcd (x+1) (y+1))
    by rw [gapDet98]; omega)

theorem detGcd98 {x y : ℕ} (hx : 0<x) :
    Nat.gcd (localStep97 x y 0) (localStep97 x y 1) = adjacent98 x y := by
  have hc : (Nat.gcd (x+1) (y+1)).Coprime (Nat.gcd x y) :=
    Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).symm
  rw [(stepDet98 (y:=y) hx).1,(stepDet98 hx).2,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]

theorem detLcm98 {x y : ℕ} (hx : 0<x) (hxy : x<y) :
    Nat.lcm (localStep97 x y 0) (localStep97 x y 1) = y-x := by
  apply Nat.mul_left_cancel (detPositive98 hxy)
  rw [←detGcd98 hx,Nat.gcd_mul_lcm,detGcd98 hx,(stepDet98 hx).1,(stepDet98 hx).2,
    ←gapDet98 x y]
  ring

end Stage98
