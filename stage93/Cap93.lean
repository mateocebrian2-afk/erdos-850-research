import Join93
import Size93

namespace Stage93

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem toHeight {Y f : ℤ} (hy : 5 ≤ Y) (hf : 0 < f)
    (hu : f < 2^150*Y^26) (hd : ((Y-1)*Y*(Y+1))^9 ∣ 512*f) :
    Y < 2^160 := by
  let P := (Y-1)*Y*(Y+1)
  have hy0 : 0<Y := by omega
  have ht : 0<P := by
    unfold P
    have : 0<Y-1 := by omega
    positivity
  have hs : P^9 ≤ 512*f := Int.le_of_dvd (by positivity) hd
  have h9 : 16*Y^3 ≤ 17*P := by
    unfold P
    have hh : 17 ≤ Y^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh hy0.le]
  have h10 : (16:ℤ)^9*Y^27 ≤ 17^9*P^9 := by
    have t := pow_le_pow_left₀ (by positivity) h9 9
    rwa [mul_pow,mul_pow,←pow_mul] at t
  have hsmall : Y^27 < 2*P^9 := by
    apply lt_of_mul_lt_mul_left _ (by decide : (0:ℤ) ≤ 16^9)
    exact h10.trans_lt (by rw [←mul_assoc]; exact mul_lt_mul_of_pos_right (by decide) (pow_pos ht 9))
  apply lt_of_mul_lt_mul_right _ (show (0:ℤ) ≤ Y^26 by positivity)
  calc
    Y*Y^26 = Y^27 := by ring
    _ < 2*P^9 := hsmall
    _ ≤ 2*(512*f) := mul_le_mul_of_nonneg_left hs (by decide)
    _ < 2*(512*(2^150*Y^26)) := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left hu (by decide)) (by decide)
    _ = 2^160*Y^26 := by ring

/-- The positive auxiliary polynomial costs just one power less than
    the product of the three ninth powers. -/
theorem cap93 {x y : ℕ} (hx : 2^27 ≤ x+1) (hy : (x+1)^2 ≤ y+1)
    (hd : ∀ i : ℕ, i≤2 → ((y:ℤ)+i)^9 ∣ big93 ((x:ℤ)+1) ((y:ℤ)+1)) :
    y+1 < 2^160 := by
  have ht : 5 ≤ y+1 := by nlinarith
  obtain ⟨hl,hu⟩ := size93 (X:=(x:ℤ)+1) (Y:=(y:ℤ)+1) (by exact_mod_cast hx)
    (by exact_mod_cast hy)
  have hj := join93 (y:=y) (f:=big93 ((x:ℤ)+1) ((y:ℤ)+1)) (by omega)
    (by simpa using hd 0 (by decide)) (by simpa using hd 1 (by decide))
    (by simpa using hd 2 (by decide))
  have hk := toHeight (Y:=(y:ℤ)+1) (by exact_mod_cast ht) hl hu (by
    rw [show (y:ℤ)+1-1=y by ring, show (y:ℤ)+1+1=y+2 by ring]
    exact hj)
  exact_mod_cast hk

end Stage93
#print axioms Stage93.cap93
