import Rad91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

/-- Above the square the common multiplier alone bounds the upper triple. -/
theorem upperSquare91 {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hY : (x+1)^2 ≤ y+1) (h2 : 2 ∣ y → 2 ∣ x) : y+1 < 7573500^2 * (excess90 x y)^6 := by
  obtain ⟨he,hd⟩ := common91 (x:=x) (hx.trans hxy)
  have hl := growth91 hx hY he hd h2
  apply Nat.lt_of_mul_lt_mul_left (a:=y+1)
  calc
    (y+1)*(y+1) = (y+1)^2 := by rw [pow_two]
    _ < (7573500*(x+1)*(excess90 x y)^3)^2 :=
      Nat.pow_lt_pow_left hl (by decide)
    _ = (x+1)^2 * (7573500^2 * (excess90 x y)^6) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hY

private theorem radMin {a : ℕ} (ha : 2 ≤ a) : 2 ≤ rad91 a := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  exact hp.two_le.trans (Nat.le_of_dvd (radPos91 _) (radSupport91 (by omega) hp hd))

/-- The largest entry of a triple of excesses is absolutely bounded. -/
theorem max91 {a b c : ℕ} (ha : 2 ≤ a) (hb : b ≤ a) (hc : c ≤ a)
    (hm : mod91 a ≤ 7573500^2*(a*b*c)^6) : a ≤ 12148 := by
  have ha0 : 0 < a := by omega
  have hu : a^3*(rad91 a)^5 ≤ 7573500^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<a^18 by positivity)
    calc
      a^3*(rad91 a)^5*a^18 = a^21*(rad91 a)^5 := by ring
      _ ≤ _ := hm
      _ ≤ 7573500^2*(a*a*a)^6 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left a hb) hc) _)
      _ = _ := by ring
  by_contra! h
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_left (show 12149 ≤ a by omega) 3)
    (Nat.pow_le_pow_left (radMin ha) 5)
  exact (by decide : ¬ (12149:ℕ)^3*2^5 ≤ 7573500^2) (ht.trans hu)

/-- With only one nontrivial excess, only 3 and 4 need to be tested. -/
theorem lone91 {a : ℕ} (ha : 0 < a) (hl : 2^54 < 7573500^2*a^6)
    (hm : mod91 a ≤ 7573500^2*a^6) : a=3 ∨ a=4 := by
  have h3 : 3 ≤ a := by
    by_contra! h
    have hu := Nat.mul_le_mul_left (7573500^2) (Nat.pow_le_pow_left (show a≤2 by omega) 6)
    exact (by decide : ¬ (2:ℕ)^54 < 7573500^2*2^6) (hl.trans_le hu)
  have hu : a^15*(rad91 a)^5 ≤ 7573500^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<a^6 by positivity)
    rw [show a^15*(rad91 a)^5*a^6=a^21*(rad91 a)^5 by ring]
    exact hm
  have h8 : a < 8 := by
    by_contra! h
    have ht := Nat.mul_le_mul (Nat.pow_le_pow_left h 15)
      (Nat.pow_le_pow_left (radMin (by omega : 2 ≤ a)) 5)
    exact (by decide : ¬ (8:ℕ)^15*2^5 ≤ 7573500^2) (ht.trans hu)
  by_contra! hn
  rcases (show a=5 ∨ a=6 ∨ a=7 by omega) with rfl|rfl|rfl
  · have hh : 5 ≤ rad91 5 :=
      Nat.le_of_dvd (radPos91 _) (radSupport91 (by decide) (by decide) (by decide))
    have hj := Nat.mul_le_mul_left (5^15) (Nat.pow_le_pow_left hh 5)
    exact (by decide : ¬ (5:ℕ)^15*5^5 ≤ 7573500^2) (hj.trans hu)
  · have hh : 3 ≤ rad91 6 :=
      Nat.le_of_dvd (radPos91 _) (radSupport91 (by decide) (by decide) (by decide))
    have hj := Nat.mul_le_mul_left (6^15) (Nat.pow_le_pow_left hh 5)
    exact (by decide : ¬ (6:ℕ)^15*3^5 ≤ 7573500^2) (hj.trans hu)
  · have hh : 7 ≤ rad91 7 :=
      Nat.le_of_dvd (radPos91 _) (radSupport91 (by decide) (by decide) (by decide))
    have hj := Nat.mul_le_mul_left (7^15) (Nat.pow_le_pow_left hh 5)
    exact (by decide : ¬ (7:ℕ)^15*7^5 ≤ 7573500^2) (hj.trans hu)

end Stage91
#print axioms Stage91.max91
#print axioms Stage91.lone91
