import GrowthJoin90
import GrowthLocal90
import GrowthSign90

namespace Stage90
set_option maxHeartbeats 1500000

/-- All three divisibility conditions may use the same multiplier.
    Hence the least common multiple of the excesses suffices. -/
theorem growth90 {x y e : ℕ} (hx : 0 < x) (hxy : (x+1)^2 ≤ y+1) (he : 0 < e)
    (H : ∀ i : ℕ, i ≤ 2 → y+i ∣ e*(x+i)^5) :
    y+1 < 15147000*(x+1)*e^3 := by
  have hx' : (2:ℤ) ≤ x+1 := by omega
  have hxy' : ((x:ℤ)+1)^2 ≤ y+1 := by exact_mod_cast hxy
  have hy : 0 < y := by nlinarith
  have hy' : (0:ℤ) < y := by omega
  have he' : (0:ℤ) < e := by omega
  let f := growthForm90 ((x:ℤ)+1) ((y:ℤ)+1)
  have hf : 0 < f := positiveForm90 hx' hxy'
  have h0 := leftForm90 (x:=(x:ℤ)) (y:=(y:ℤ)) (e:=(e:ℤ))
    (by exact_mod_cast H 0 (by decide))
  have h1 := centerForm90 (x:=(x:ℤ)+1) (y:=(y:ℤ)+1) (e:=(e:ℤ))
    (by exact_mod_cast H 1 (by decide))
  have h2 := rightForm90 (x:=(x:ℤ)+2) (y:=(y:ℤ)+2) (e:=(e:ℤ))
    (by exact_mod_cast H 2 (by decide))
  rw [show (x:ℤ)+2-1=x+1 by ring, show (y:ℤ)+2-1=y+1 by ring] at h2
  have hd := join90 (f:=(e:ℤ)^3*f) hy h0 h1 h2
  have hh := Int.le_of_dvd (mul_pos (by decide : (0:ℤ)<8) (mul_pos (pow_pos he' 3) hf)) hd
  have hu := boundForm90 hx' hxy'
  rw [show (y:ℤ)+1-1=y by ring,show (y:ℤ)+1+1=y+2 by ring] at hu
  let J := ((y:ℤ)*(y+1)*(y+2))^3
  have hJ : 0 < J := by unfold J; positivity
  change ((y:ℤ)+1)*f < 1893375*((x:ℤ)+1)*J at hu
  change J ≤ 8*((e:ℤ)^3*f) at hh
  have hmain : (y:ℤ)+1 < 15147000*((x:ℤ)+1)*(e:ℤ)^3 := by
    apply lt_of_mul_lt_mul_right _ hJ.le
    linarith only [mul_le_mul_of_nonneg_right hh (show 0≤(y:ℤ)+1 by omega),
      mul_lt_mul_of_pos_right hu (show 0 < (e:ℤ)^3 by positivity)]
  exact_mod_cast hmain

end Stage90
#print axioms Stage90.growth90
