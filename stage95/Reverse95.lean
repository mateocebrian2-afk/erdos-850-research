import ReverseSize95
import ReverseLocal95
import Height91

namespace Stage95
open Stage90 Stage91
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

private theorem closeToCube {x : ℕ} (hx : 64 ≤ x+1) :
    31*(x+1)^3 ≤ 32*(x*(x+1)*(x+2)) := by
  have ht := Nat.pow_le_pow_left hx 2
  nlinarith [Nat.mul_le_mul_right (x+1) ht]

private theorem revPos {x : ℕ} (hx : 0 < x) (y k : ℕ) : 0 < revProduct95 x y k := by
  have h {a : ℕ} (ha : 0<a) (b : ℕ) : 0 < revExcess95 a b k :=
    Nat.div_pos (Nat.gcd_le_left _ ha) (Nat.gcd_pos_of_pos_left _ ha)
  exact Nat.mul_pos (Nat.mul_pos (h hx _) (h (by omega) _)) (h (by omega) _)

private theorem smallCenter {x y : ℕ} (h : x<y) (hx : x+1 < 64) :
    (x+1)*(y+1)^2 < 2^18*(y-x)^2 := by
  have hy : 1 ≤ y-x := by omega
  have hr : y+1 ≤ 64*(y-x) := by omega
  calc
    _ ≤ (x+1)*(64*(y-x))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
    _ < 64*(64*(y-x))^2 := Nat.mul_lt_mul_of_pos_right hx (by positivity)
    _ = _ := by ring

/-- Two-sided gap estimate below the square. No support hypothesis is required. -/
theorem reverse95 {x y : ℕ} (hx : 0<x) (hxy : x<y) (hy : y+1 ≤ (x+1)^2) :
    (x+1)*(y+1)^2 < 2^18*(y-x)^2*(revProduct95 x y 2)^3*(revProduct95 y x 5)^2 := by
  let R := revProduct95 x y 2
  let S := revProduct95 y x 5
  have hr : 0<R := revPos hx _ _
  have hs : 0<S := revPos (hx.trans hxy) _ _
  change (x+1)*(y+1)^2 < 2^18*(y-x)^2*R^3*S^2
  rcases lt_or_ge (x+1) 64 with hlo|hhi
  · exact (smallCenter hxy hlo).trans_le ((Nat.le_mul_of_pos_right _ (pow_pos hr 3)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hs 2)))
  let f := reverseForm95 ((x:ℤ)+1) ((y:ℤ)+1)
  have hf : 0 < f := reversePositive95 (by omega) (by omega)
  have hh : f.natAbs ≤ 700*(y-x)^2*((x+1)^8*(y+1)^4) := by
    have H := reverseUpper95 (x:=(x:ℤ)+1) (y:=(y:ℤ)+1)
      (by omega) (by omega) (by exact_mod_cast hy)
    rw [show (y:ℤ)+1-(x+1) = ((y-x:ℕ):ℤ) by omega] at H
    change f ≤ _ at H
    have he : (f.natAbs:ℤ) = f := by rw [Int.natCast_natAbs,abs_of_pos hf]
    rw [← he] at H
    exact_mod_cast H
  have hf' : 0 < f.natAbs := Int.natAbs_pos.mpr hf.ne'
  have hl := Nat.le_of_dvd (show 0<R^3*S^2*(2^8*f.natAbs) by positivity) (reverseDiv95 x y)
  have hp := Nat.mul_le_mul (Nat.pow_le_pow_left (closeToCube hhi) 3)
    (Nat.pow_le_pow_left (closeToCube (by omega : 64 ≤ y+1)) 2)
  have hd : 0 < y-x := by omega
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (31^5*((x+1)^8*(y+1)^4)))
  calc
    _ = (31*(x+1)^3)^3*(31*(y+1)^3)^2 := by ring
    _ ≤ _ := hp
    _ = 32^5*((x*(x+1)*(x+2))^3*(y*(y+1)*(y+2))^2) := by ring
    _ ≤ 32^5*(R^3*S^2*(2^8*f.natAbs)) := Nat.mul_le_mul_left _ hl
    _ ≤ 32^5*(R^3*S^2*(2^8*(700*(y-x)^2*((x+1)^8*(y+1)^4)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh))
    _ = (32^5*2^8*700)*((y-x)^2*R^3*S^2*((x+1)^8*(y+1)^4)) := by ring
    _ < (2^18*31^5)*((y-x)^2*R^3*S^2*((x+1)^8*(y+1)^4)) :=
      Nat.mul_lt_mul_of_pos_right (by decide : 32^5*2^8*700<2^18*31^5) (by positivity)
    _ = _ := by ring

/-- An uncapped residual inequality valid at every height. -/
theorem globalReverse95 {x y : ℕ} (hx : 0<x) (hxy : x<y) (hp : 2∣y → 2∣x) :
    x+1 < 7573500*(revProduct95 x y 2 * revProduct95 y x 5)^3 := by
  have hr := revPos hx y 2
  have hs := revPos (hx.trans hxy) x 5
  rw [mul_pow,←mul_assoc]
  rcases le_total (y+1) ((x+1)^2) with hy|hy
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((y+1)^2))
    apply (reverse95 hx hxy hy).trans_le
    calc
      _ = 2^18 * (revProduct95 x y 2)^3 * (revProduct95 y x 5)^2 * (y-x)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (by decide : 2^18≤7573500)) (Nat.pow_le_pow_right hs (by decide : 2≤3)))
        (Nat.pow_le_pow_left (by omega : y-x≤y+1) _)
  obtain ⟨he,hc⟩ := common91 (x:=x) (hx.trans hxy)
  have hu := growth91 hx hy he hc hp
  rw [excessProduct91 hp] at hu
  have hu' : x+1 < 7573500 * (revProduct95 y x 5)^3 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (x+1))
    rw [←pow_two]
    apply hy.trans_lt
    rw [mul_left_comm,←mul_assoc]
    exact hu
  exact hu'.trans_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos hr 3)))

end Stage95
#print axioms Stage95.reverse95
#print axioms Stage95.globalReverse95
