import Even91
import Cross91

namespace Stage91
open Stage90
set_option maxHeartbeats 2500000

/- Apply the stronger join of Even91 to both height arguments in stage 90. -/

/-- All three divisibility conditions may use the same multiplier.
    Hence the least common multiple of the excesses suffices. -/
theorem growth91 {x y e : ℕ} (hx : 0 < x) (hxy : (x+1)^2 ≤ y+1) (he : 0 < e)
    (H : ∀ i : ℕ, i ≤ 2 → y+i ∣ e*(x+i)^5) (hp : 2 ∣ y → 2 ∣ x) :
    y+1 < 7573500*(x+1)*e^3 := by
  have hx' : (2:ℤ) ≤ x+1 := by omega
  have hxy' : ((x:ℤ)+1)^2 ≤ y+1 := by exact_mod_cast hxy
  have hy : 0 < y := by nlinarith
  have hy' : (0:ℤ) < y := by omega
  have he' : (0:ℤ) < e := by omega
  let f := growthForm90 ((x:ℤ)+1) ((y:ℤ)+1)
  have hf : 0 < f := positiveForm90 hx' hxy'
  have hd := joinFour91 (by omega : 0 < y) H hp
  have hh := Int.le_of_dvd (mul_pos (by decide : (0:ℤ)<4) (mul_pos (pow_pos he' 3) hf)) hd
  have hu := boundForm90 hx' hxy'
  rw [show (y:ℤ)+1-1=y by ring,show (y:ℤ)+1+1=y+2 by ring] at hu
  let J := ((y:ℤ)*(y+1)*(y+2))^3
  have hJ : 0 < J := by unfold J; positivity
  change ((y:ℤ)+1)*f < 1893375*((x:ℤ)+1)*J at hu
  change J ≤ 4*((e:ℤ)^3*f) at hh
  have hmain : (y:ℤ)+1 < 7573500*((x:ℤ)+1)*(e:ℤ)^3 := by
    apply lt_of_mul_lt_mul_right _ hJ.le
    linarith only [mul_le_mul_of_nonneg_right hh (show 0≤(y:ℤ)+1 by omega),
      mul_lt_mul_of_pos_right hu (show 0 < (e:ℤ)^3 by positivity)]
  exact_mod_cast hmain



private theorem formToHeight91 {x y e : ℕ} (he : 0 < e) {f : ℤ} (hnz : f ≠ 0)
    (hd : ((y:ℤ)*(y+1)*(y+2))^3 ∣ 4*((e:ℤ)^3*f))
    (hl : 0 < 1893375*((x:ℤ)+1)^17+f) (hu : 0 < 1893375*((x:ℤ)+1)^17-f) :
    (y*(y+1)*(y+2))^3 < 7573500*(x+1)^17*e^3 := by
  have hd' : (y*(y+1)*(y+2))^3 ∣ 4*(e^3*f.natAbs) := by
    have hg : (((y*(y+1)*(y+2))^3:ℕ):ℤ) ∣ 4*((e:ℤ)^3*f) := by push_cast; exact hd
    have he' := Int.natAbs_dvd_natAbs.mpr hg
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at he'
    exact he'
  have hf : 0 < f.natAbs := Int.natAbs_pos.mpr hnz
  apply lt_of_le_of_lt (Nat.le_of_dvd (show 0<4*(e^3*f.natAbs) by positivity) hd')
  have hlt : (f.natAbs:ℤ) < 1893375*((x:ℤ)+1)^17 := by
    rw [Int.natCast_natAbs]
    exact abs_lt.mpr ⟨neg_lt_iff_pos_add.mpr (by rw [add_comm]; exact hl),sub_pos.mp hu⟩
  have hh : f.natAbs < 1893375*(x+1)^17 := by exact_mod_cast hlt
  have hh' := Nat.mul_lt_mul_of_pos_left hh (show 0<e^3 by positivity)
  exact (Nat.mul_lt_mul_of_pos_left hh' (by decide : 0<4)).trans_eq (by ring)

theorem bandHeight91 {x y e : ℕ} (he : 0 < e) (hx : 0 < x) (hxy : x < y)
    (hy : y+1 ≤ (x+1)^2) (H : ∀ i : ℕ, i ≤ 2 → y+i ∣ e*(x+i)^5) (hp : 2 ∣ y → 2 ∣ x)
    (hnz : growthForm90 ((x:ℤ)+1) ((y:ℤ)+1) ≠ 0) :
    (y*(y+1)*(y+2))^3 < 7573500*(x+1)^17*e^3 := by
  have hx' : (2:ℤ) ≤ x+1 := by omega
  have hy' : (0:ℤ) < y+1 := by omega
  have hxy' : (y:ℤ)+1 ≤ ((x:ℤ)+1)^2 := by exact_mod_cast hy
  have hd := joinFour91 (by omega : 0 < y) H hp
  have hl := lowerBand90 hx' hy' hxy'
  have hu := upperBand90 hx' hy' hxy'
  exact formToHeight91 he hnz hd hl hu
theorem subquadratic91 {x y e : ℕ} (hx : 240 ≤ x+1) (hxy : x < y)
    (hs : ∀ p : ℕ, Nat.Prime p → (p ∣ x+1 ↔ p ∣ y+1))
    (hy : y+1 ≤ (x+1)^2) (he : 0 < e)
    (H : ∀ i : ℕ, i ≤ 2 → y+i ∣ e*(x+i)^5) (hp : 2 ∣ y → 2 ∣ x) :
    (y*(y+1)*(y+2))^3 < 7573500*(x+1)^17*e^3 := by
  have hn := nonzero90 hx (by omega : 0<y+1) hy hs
  refine bandHeight91 he (by omega) hxy hy H hp ?_
  push_cast at hn
  exact hn

/-- All height ratios and arbitrary multiplicities. Use central support equality and the endpoint parity implication. At the square both inequalities hold. -/
theorem allHeights91 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hp : 2 ∣ y → 2 ∣ x)
    (hs : ∀ p : ℕ, Nat.Prime p → (p ∣ x+1 ↔ p ∣ y+1)) :
    (y+1 ≤ (x+1)^2 →
      (y*(y+1)*(y+2))^3 < 7573500*(x+1)^17*(excess90 x y)^3) ∧
    ((x+1)^2 ≤ y+1 → y+1 < 7573500*(x+1)*(excess90 x y)^3) := by
  obtain ⟨he,H⟩ := common91 (x:=x) (y:=y) (by omega)
  refine ⟨?_,fun h => growth91 hx h he H hp⟩
  intro h
  rcases lt_or_ge (x+1) 240 with hlt|hge
  · have hh : y*(y+1)*(y+2) < (y+1)^3 := by nlinarith
    calc
      _ < ((y+1)^3)^3 := Nat.pow_lt_pow_left hh (by decide)
      _ ≤ (((x+1)^2)^3)^3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h _) _
      _ = (x+1)*(x+1)^17 := by rw [←pow_mul,←pow_mul]; ring
      _ ≤ 7573500*(x+1)^17 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  exact subquadratic91 hge hxy hs h he H hp

end Stage91
#print axioms Stage91.allHeights91
