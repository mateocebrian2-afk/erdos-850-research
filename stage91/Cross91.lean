import Tail91
import Convex91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

/-- Eliminate a common multiplier, retaining the gains A and losses R. -/
theorem cancel91 {B C E A R m j a : ℕ} (hA : 0 < A)
    (ha : 0 < a) (hj : 3*j ≤ m*a)
    (low : B^m < C*E^3) (up : E^a*A ≤ B^j*R) :
    B^(m*a-3*j)*A^3 < C^a*R^3 := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (B^(3*j)))
  calc
    B^(3*j)*(B^(m*a-3*j)*A^3) = (B^m)^a * A^3 := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj, pow_mul]
    _ < (C*E^3)^a * A^3 :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left low ha.ne') (by positivity)
    _ = C^a * (E^a*A)^3 := by
      rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm 3 a, pow_mul, mul_assoc]
    _ ≤ C^a * (B^j*R)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)
    _ = B^(3*j)*(C^a*R^3) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm j 3]
      ring

/-- Transfer a bound at Y to a bound at X when Y ≥ X². -/
theorem square91 {X Y A R a j : ℕ} (hY : X^2 ≤ Y) (hj : 18*j ≤ a)
    (H : Y^(a-9*j)*A < (15147000*X)^a*R) :
    X^(a-18*j)*A < 15147000^a*R := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (X^a))
  calc
    X^a*(X^(a-18*j)*A) = (X^2)^(a-9*j)*A := by
      rw [←mul_assoc, ←pow_add, ←pow_mul, show a+(a-18*j) = 2*(a-9*j) by omega]
    _ ≤ Y^(a-9*j)*A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hY _)
    _ < _ := H
    _ = X^a*(15147000^a*R) := by rw [mul_pow]; ring

/-- Expose the common multiplier from Strip90 for use without a support hypothesis. -/
theorem common91 {x y : ℕ} (hy : 0 < y) : 0 < excess90 x y ∧
    ∀ i : ℕ, i ≤ 2 → y+i ∣ excess90 x y * (x+i)^5 := by
  have pos (s t : ℕ) (ht : 0<t) : 0<upperPart90 s t :=
    Nat.div_pos (Nat.gcd_le_left _ ht) (Nat.gcd_pos_of_pos_left _ ht)
  refine ⟨Nat.lcm_pos (pos _ _ hy)
    (Nat.lcm_pos (pos _ _ (by omega)) (pos _ _ (by omega))),?_⟩
  intro i hi
  have h : upperPart90 (x+i) (y+i) ∣ excess90 x y := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
    · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
  rw [mul_comm]
  exact dvd_trans (Nat.dvd_mul_of_div_dvd (Nat.gcd_dvd_left _ _) h)
    (mul_dvd_mul (Nat.gcd_dvd_right _ _) (dvd_refl _))

/-- A common height estimate, independent of how the upper bound was proved. -/
theorem high91 {x y a j A R : ℕ} (hx : 0 < x) (hxy : x < y)
    (hY : (x+1)^2 ≤ y+1) (ha : 0 < a) (hj : 18*j ≤ a) (hA : 0 < A)
    (up : (excess90 x y)^a*A ≤ (y*(y+1)*(y+2))^j*R) :
    (y+1)^(a-9*j)*A^3 < (15147000*(x+1))^a*R^3 ∧
    (x+1)^(a-18*j)*A^3 < 15147000^a*R^3 := by
  have P : y*(y+1)*(y+2) ≤ (y+1)^3 := by nlinarith
  have U : (excess90 x y)^a*A ≤ (y+1)^(3*j)*R := by
    rw [pow_mul]
    exact up.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left P _))
  obtain ⟨he,hd⟩ := common91 (x:=x) (hx.trans hxy)
  have L := growth90 hx hY he hd
  have H := cancel91 (m:=1) (C:=15147000*(x+1)) hA ha (by omega)
    (by simpa only [pow_one] using L) U
  rw [one_mul, show 3*(3*j) = 9*j by omega] at H
  exact ⟨H, square91 hY hj H⟩

/-- Below the square, charged to the part above a/b. -/
theorem subTail91 {x y a b : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : ∀ p : ℕ, Nat.Prime p → (p ∣ x+1 ↔ p ∣ y+1))
    (hY : y+1 ≤ (x+1)^2) (hb : 0 < b) (ha : 5*b ≤ a) :
    (y*(y+1)*(y+2))^(15*b) < (15147000*(x+1)^17)^a*(tail91 x y a b)^15 := by
  have H := cancel91 (by decide : 0 < 1) (show 0 < a by omega)
    (show 3*(a-5*b) ≤ 3*a by omega) ((allHeights90 hx hxy hs).1 hY)
    (by simpa only [mul_one] using tailBound91 hx hxy ha :
      (excess90 x y)^a * 1 ≤ (y*(y+1)*(y+2))^(a-5*b)*(tail91 x y a b)^5)
  rw [one_pow, mul_one, show 3*a-3*(a-5*b) = 15*b by omega,
    ← pow_mul (tail91 x y a b)] at H
  exact H

/-- Above the square. No a priori cap on any multiplicity is needed. -/
theorem superTail91 {x y a b : ℕ} (hx : 0 < x) (hxy : x < y)
    (hY : (x+1)^2 ≤ y+1) (hb : 0 < b) (ha : 5*b ≤ a) (hc : 17*a ≤ 90*b) :
    (y+1)^(45*b-8*a) < (15147000*(x+1))^a*(tail91 x y a b)^15 ∧
    (x+1)^(90*b-17*a) < 15147000^a*(tail91 x y a b)^15 := by
  have U := tailBound91 hx hxy ha
  rw [← mul_one ((excess90 x y)^a)] at U
  have H := high91 hx hxy hY (by omega) (by omega) (by decide) U
  rw [one_pow, mul_one, mul_one, ← pow_mul (tail91 x y a b),
    show a-9*(a-5*b) = 45*b-8*a by omega,
    show a-18*(a-5*b) = 90*b-17*a by omega] at H
  exact H

/-- A refinement that keeps the common prime powers. -/
theorem superMass91 {x y a b : ℕ} (hx : 0 < x) (hxy : x < y)
    (hY : (x+1)^2 ≤ y+1) (hb : 0 < b) (ha : 5*b ≤ a) (hc : 17*a ≤ 89*b) :
    (x+1)^(89*b-17*a)*(gMass91 x y)^(3*(a-5*b)) <
      15147000^(a-b)*(tail91 x y a b)^12 := by
  have U := tailMass91 hx hxy ha
  have g : 0 < gMass91 x y := by
    unfold gMass91
    exact Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx)
      (Nat.gcd_pos_of_pos_left _ (by omega))) (Nat.gcd_pos_of_pos_left _ (by omega))
  have H := (high91 hx hxy hY (by omega) (by omega) (by positivity) U).2
  rw [←pow_mul (gMass91 x y), Nat.mul_comm (a-5*b) 3, ← pow_mul (tail91 x y a b),
    show (a-b)-18*(a-5*b) = 89*b-17*a by omega] at H
  exact H

/-- A test for a forced increase beyond a rational slope. -/
theorem rise91 {x y a b : ℕ} (hx : 0 < x) (hxy : x < y)
    (hY : (x+1)^2 ≤ y+1) (hb : 0 < b) (ha : 5*b ≤ a) (hc : 17*a ≤ 90*b)
    (hcut : 15147000^a ≤ (x+1)^(90*b-17*a)) :
    ∃ i p : ℕ, i ≤ 2 ∧ p.Prime ∧ p ∣ tail91 x y a b ∧
      a*(x+i).factorization p < b*(y+i).factorization p := by
  apply tailWitness91 hx hxy
  by_contra! h
  have H := (superTail91 hx hxy hY hb ha hc).2
  have H' := H.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 15))
  rw [one_pow,mul_one] at H'
  exact H'.not_ge hcut

end Stage91
#print axioms Stage91.rise91
#print axioms Stage91.subTail91
#print axioms Stage91.superMass91
