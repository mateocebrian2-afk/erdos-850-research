import Height91

namespace Stage92
open Stage90 Stage91
set_option maxHeartbeats 1500000

/-- Keeping the integral quotient of the auxiliary polynomial transfers
    both rational bounds on the polynomial to a common natural number. -/
theorem integer92 {x y E : ℕ} (hx : 0 < x) (hY : (x+1)^2 ≤ y+1) (he : 0<E)
    (H : ∀ i : ℕ, i≤2 → y+i ∣ E*(x+i)^5) (hp : 2∣y → 2∣x)
    (a b : ℕ) (gap : (a:ℤ)*((x:ℤ)+1)*((y:ℤ)*(y+1)*(y+2))^3 <
      (b:ℤ)*growthForm90 ((x:ℤ)+1) ((y:ℤ)+1))
    (c d : ℕ) (gap' : (d:ℤ)*growthForm90 ((x:ℤ)+1) ((y:ℤ)+1) <
      (c:ℤ)*((x:ℤ)+1)*((y:ℤ)*(y+1)*(y+2))^3) :
    ∃ D : ℕ, D*(y+1) < 7573500*(x+1)*E^3 ∧
      4*a*(x+1)*E^3 < D*b ∧ D*d < 4*c*(x+1)*E^3 := by
  have hx' : (2:ℤ) ≤ x+1 := by omega
  have hY' : ((x:ℤ)+1)^2 ≤ y+1 := by exact_mod_cast hY
  have hy : 0 < y := by nlinarith
  have hy' : (0:ℤ) < y := by omega
  have he' : (0:ℤ) < E := by omega
  let f := growthForm90 ((x:ℤ)+1) ((y:ℤ)+1)
  let J := ((y:ℤ)*(y+1)*(y+2))^3
  have hJ : 0 < J := by unfold J; positivity
  have hf : 0 < f := positiveForm90 hx' hY'
  obtain ⟨q,hq⟩ := joinFour91 hy H hp
  change 4*((E:ℤ)^3*f) = J*q at hq
  have hqpos : 0 < q := by
    apply lt_of_mul_lt_mul_left _ hJ.le
    rw [mul_zero, ←hq]
    exact mul_pos (by decide) (mul_pos (pow_pos he' 3) hf)
  have hu := boundForm90 hx' hY'
  rw [show (y:ℤ)+1-1=y by ring, show (y:ℤ)+1+1=y+2 by ring] at hu
  change ((y:ℤ)+1)*f < 1893375*((x:ℤ)+1)*J at hu
  change (a:ℤ)*((x:ℤ)+1)*J < (b:ℤ)*f at gap
  change (d:ℤ)*f < (c:ℤ)*((x:ℤ)+1)*J at gap'
  have hE : 0 < (E:ℤ)^3 := pow_pos he' 3
  have lo : q*((y:ℤ)+1) < 7573500*((x:ℤ)+1)*(E:ℤ)^3 := by
    apply lt_of_mul_lt_mul_left _ hJ.le
    rw [←mul_assoc J q, ←hq]
    linarith only [mul_lt_mul_of_pos_right hu hE]
  have hi : 4*(a:ℤ)*((x:ℤ)+1)*(E:ℤ)^3 < q*b := by
    apply lt_of_mul_lt_mul_left _ hJ.le
    rw [←mul_assoc J q, ←hq]
    linarith only [mul_lt_mul_of_pos_right gap hE]
  have last : q*d < 4*(c:ℤ)*((x:ℤ)+1)*(E:ℤ)^3 := by
    apply lt_of_mul_lt_mul_left _ hJ.le
    rw [←mul_assoc J q, ←hq]
    linarith only [mul_lt_mul_of_pos_right gap' hE]
  refine ⟨q.toNat, ?_, ?_, ?_⟩
  · rw [←Int.toNat_of_nonneg hqpos.le] at lo
    exact_mod_cast lo
  · rw [←Int.toNat_of_nonneg hqpos.le] at hi
    exact_mod_cast hi
  · rw [←Int.toNat_of_nonneg hqpos.le] at last
    exact_mod_cast last

end Stage92
#print axioms Stage92.integer92
