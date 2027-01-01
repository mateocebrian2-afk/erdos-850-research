import Nonzero90
import Height90

namespace Stage90
set_option maxHeartbeats 1500000

def upperPart90 (x y : ℕ) := y / Nat.gcd y (x^5)

def excess90 (x y : ℕ) :=
  Nat.lcm (upperPart90 x y)
    (Nat.lcm (upperPart90 (x+1) (y+1)) (upperPart90 (x+2) (y+2)))

private theorem common90 {x y : ℕ} (hy : 0 < y) : 0 < excess90 x y ∧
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

/-- The subquadratic range with an arbitrary common multiplier. -/
theorem subquadratic90 {x y e : ℕ} (hx : 240 ≤ x+1) (hxy : x < y)
    (hs : ∀ p : ℕ, Nat.Prime p → (p ∣ x+1 ↔ p ∣ y+1))
    (hy : y+1 ≤ (x+1)^2) (he : 0 < e)
    (H : ∀ i : ℕ, i ≤ 2 → y+i ∣ e*(x+i)^5) :
    (y*(y+1)*(y+2))^3 < 15147000*(x+1)^17*e^3 := by
  have hn := nonzero90 hx (by omega : 0<y+1) hy hs
  refine bandHeight90 he (by omega) hxy hy H ?_
  push_cast at hn
  exact hn

/-- All height ratios and arbitrary multiplicities. Only central support
    equality is used. At the square both inequalities hold. -/
theorem allHeights90 {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : ∀ p : ℕ, Nat.Prime p → (p ∣ x+1 ↔ p ∣ y+1)) :
    (y+1 ≤ (x+1)^2 →
      (y*(y+1)*(y+2))^3 < 15147000*(x+1)^17*(excess90 x y)^3) ∧
    ((x+1)^2 ≤ y+1 → y+1 < 15147000*(x+1)*(excess90 x y)^3) := by
  obtain ⟨he,H⟩ := common90 (x:=x) (y:=y) (by omega)
  refine ⟨?_,fun h => growth90 hx h he H⟩
  intro h
  rcases lt_or_ge (x+1) 240 with hlt|hge
  · have hh : y*(y+1)*(y+2) < (y+1)^3 := by nlinarith
    calc
      _ < ((y+1)^3)^3 := Nat.pow_lt_pow_left hh (by decide)
      _ ≤ (((x+1)^2)^3)^3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h _) _
      _ = (x+1)*(x+1)^17 := by rw [←pow_mul,←pow_mul]; ring
      _ ≤ 15147000*(x+1)^17 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  exact subquadratic90 hge hxy hs h he H

/-- All sizes y > x. The supports only enter the proof at the center.
    A one-sided bound on the rises gives the exponent 17/9. -/
theorem oneSided90 {x y : ℕ} (hx : 15147000 ≤ x+1) (hxy : x < y)
    (hs : ∀ p : ℕ, Nat.Prime p → (p ∣ x+1 ↔ p ∣ y+1))
    (hdiv : ∀ i : ℕ, i ≤ 2 → y+i ∣ (x+i)^5) :
    y+1 < (x+1)^2 ∧ (y*(y+1)*(y+2))^3 < 15147000*(x+1)^17 := by
  have hx0 : 0 < x := by omega
  have hy : y+1 < (x+1)^2 := by
    by_contra! h
    have hh := growth90 hx0 h (by decide : 0<1) (fun i hi => by simpa using hdiv i hi)
    simp only [one_pow,mul_one] at hh
    exact hh.not_ge ((Nat.mul_le_mul_right _ hx).trans (by rwa [←sq]))
  refine ⟨hy,?_⟩
  have h := subquadratic90 (by omega : 240 ≤ x+1) hxy hs hy.le
    (by decide : 0 < 1) (fun i hi => by simpa using hdiv i hi)
  simpa only [one_pow,mul_one] using h

/-- Necessary inequalities for any match whose corresponding multiplicities
    never differ by a factor above five. No support or prime-count bound. -/
theorem strip90 {x y : ℕ} (hx : 15147000 ≤ x+1) (hxy : x < y)
    (hs : ∀ p : ℕ, Nat.Prime p → (p ∣ x+1 ↔ p ∣ y+1))
    (hm : ∀ i : ℕ, i ≤ 2 → ∀ p : ℕ, Nat.Prime p →
      (x+i).factorization p ≤ 5*(y+i).factorization p ∧
      (y+i).factorization p ≤ 5*(x+i).factorization p) :
    5*x*y < (y-x)^2 ∧ y+1 < (x+1)^2 ∧
      (y*(y+1)*(y+2))^3 < 15147000*(x+1)^17 := by
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  constructor
  · by_contra! h
    obtain ⟨i,hi,p,hp,hchange⟩ := multiplicityFive90 hx0 hxy h
    have h' := hm i hi p hp
    omega
  apply oneSided90 hx hxy hs
  intro i hi
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  rw [Nat.factorization_pow]
  intro p
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : Nat.Prime p
  · exact (hm i hi p hp).2
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

end Stage90
#print axioms Stage90.oneSided90
#print axioms Stage90.strip90
#print axioms Stage90.allHeights90
