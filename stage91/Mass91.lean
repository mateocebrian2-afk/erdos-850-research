import Product91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

/-- Product of the three gcds, with both endpoint occurrences counted. -/
def gMass91 (x y : ℕ) :=
  Nat.gcd x y * Nat.gcd (x+1) (y+1) * Nat.gcd (x+2) (y+2)

private theorem localBudget91 (r s t k : ℕ) (h : min t s = min r s) :
    min r s + 4*min (k*(s-min s (5*r))) t ≤ min s (5*r) := by
  by_cases hs : s ≤ 5*r
  · rw [min_eq_left hs, Nat.sub_self, mul_zero, Nat.min_eq_left (Nat.zero_le _)]
    omega
  have ht : t = r := by omega
  have hf := Nat.min_le_right (k*(s-min s (5*r))) t
  omega

/-- At every prime of the excess, the valuation of the common difference
    equals the lower valuation. The other primes only cost one gcd. -/
theorem localWeighted91 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (k : ℕ) :
    Nat.gcd x y * Nat.gcd ((upperPart90 x y)^k) (y-x) ^ 4 ∣ Nat.gcd y (x^5) := by
  have hy : 0 < y := by omega
  have hd : 0 < y-x := by omega
  have he : 0 < upperPart90 x y :=
    Nat.div_pos (Nat.gcd_le_left _ hy) (Nat.gcd_pos_of_pos_left _ hy)
  have hg := Nat.gcd_pos_of_pos_left y hx
  have hs := Nat.gcd_pos_of_pos_left (y-x) (Nat.pow_pos (n:=k) he)
  have hu := Nat.gcd_pos_of_pos_left (x^5) hy
  apply (Nat.factorization_le_iff_dvd (by positivity) hu.ne').mp
  rw [Nat.factorization_mul hg.ne' (by positivity), Nat.factorization_pow,
    Nat.factorization_gcd (by positivity) hd.ne', Nat.factorization_pow,
    Nat.factorization_gcd hx.ne' hy.ne', Nat.factorization_gcd hy.ne' (by positivity),
    Nat.factorization_pow]
  unfold upperPart90
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hy.ne' (by positivity), Nat.factorization_pow]
  intro p
  have h := congrArg (fun n : ℕ => n.factorization p) (Nat.gcd_self_sub_left hxy.le)
  dsimp only at h
  rw [Nat.factorization_gcd hd.ne' hy.ne',Nat.factorization_gcd hx.ne' hy.ne'] at h
  simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.inf_apply,
    Finsupp.tsub_apply,smul_eq_mul] at h ⊢
  exact localBudget91 _ _ _ _ h

/-- Stronger than a radical bound. For any exponent k, the part of
    y−x detected by E^k is charged four more times, in addition to the
    ordinary gcd product. The lcm divides the corresponding product, so
    we need no parity assumption here. -/
theorem massWeighted91 {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (k : ℕ) :
    excess90 x y * (gMass91 x y * Nat.gcd ((excess90 x y)^k) (y-x)^4) ∣
      y*(y+1)*(y+2) := by
  let d := y-x
  let G (i : ℕ) := Nat.gcd (x+i) (y+i)
  let R (i : ℕ) := Nat.gcd ((upperPart90 (x+i) (y+i))^k) d
  have hep : excess90 x y ∣ upperPart90 x y * upperPart90 (x+1) (y+1) *
      upperPart90 (x+2) (y+2) := by
    rw [mul_assoc]
    exact (Nat.lcm_dvd_mul _ _).trans (mul_dvd_mul (dvd_refl _) (Nat.lcm_dvd_mul _ _))
  have split : Nat.gcd ((excess90 x y)^k) (y-x) ∣ R 0 * R 1 * R 2 := by
    apply (Nat.gcd_dvd_gcd_of_dvd_left (y-x) (pow_dvd_pow_of_dvd hep k)).trans
    rw [mul_pow, mul_pow]
    exact (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans
      (mul_dvd_mul (Nat.gcd_mul_left_dvd_mul_gcd _ _ _) (dvd_refl _))
  have loc (i : ℕ) : G i * R i ^ 4 ∣ Nat.gcd (y+i) ((x+i)^5) := by
    have H := localWeighted91 (by omega : 0<x+i) (by omega : x+i<y+i) k
    rwa [show y+i-(x+i)=y-x by omega] at H
  have hm : upperPart90 x y * upperPart90 (x+1) (y+1) * upperPart90 (x+2) (y+2) *
      (Nat.gcd y (x^5) * Nat.gcd (y+1) ((x+1)^5) * Nat.gcd (y+2) ((x+2)^5)) =
        y*(y+1)*(y+2) := by
    calc
      _ = (upperPart90 x y * Nat.gcd y (x^5)) *
          (upperPart90 (x+1) (y+1) * Nat.gcd (y+1) ((x+1)^5)) *
          (upperPart90 (x+2) (y+2) * Nat.gcd (y+2) ((x+2)^5)) := by ring
      _ = _ := by rw [split91,split91,split91]
  rw [← hm]
  apply mul_dvd_mul hep
  apply (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd split 4)).trans
  have H := mul_dvd_mul (mul_dvd_mul (loc 0) (loc 1)) (loc 2)
  rw [show gMass91 x y * (R 0 * R 1 * R 2)^4 =
      G 0 * R 0 ^ 4 * (G 1 * R 1 ^ 4) * (G 2 * R 2 ^ 4) by
        change G 0 * G 1 * G 2 * (R 0 * R 1 * R 2)^4 = _
        ring]
  exact H

/-- The gap factors and ordinary gcds cannot simultaneously be too large.
    The two bounds agree at the square. -/
theorem control91 {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : ∀ p : ℕ, Nat.Prime p → (p ∣ x+1 ↔ p ∣ y+1)) (k : ℕ) :
    (y+1 ≤ (x+1)^2 →
      (gMass91 x y * Nat.gcd ((excess90 x y)^k) (y-x)^4)^3 < 15147000*(x+1)^17) ∧
    ((x+1)^2 ≤ y+1 →
      (gMass91 x y * Nat.gcd ((excess90 x y)^k) (y-x)^4)^3 < 15147000*(x+1)*(y+1)^8) := by
  let Z := gMass91 x y * Nat.gcd ((excess90 x y)^k) (y-x)^4
  have hy : 0 < y := by omega
  have hmass := massWeighted91 hx hxy k
  have hp : 0 < y*(y+1)*(y+2) := by positivity
  have hlt : excess90 x y * Z ≤ y*(y+1)*(y+2) := Nat.le_of_dvd hp hmass
  have hpow := Nat.pow_le_pow_left hlt 3
  rw [mul_pow] at hpow
  obtain ⟨hl,hu⟩ := allHeights90 hx hxy hs
  constructor
  · intro h
    have hh := hpow.trans_lt (hl h)
    rw [mul_comm _ ((excess90 x y)^3)] at hh
    exact Nat.lt_of_mul_lt_mul_left hh
  intro h
  have hgap : y*(y+1)*(y+2) < (y+1)^3 := by nlinarith
  have hcube := Nat.pow_lt_pow_left hgap (by decide : (3:ℕ)≠0)
  rw [←pow_mul] at hcube
  have hv : (excess90 x y)^3 * Z^3 < (y+1)^9 := hpow.trans_lt hcube
  have hmass0 : 0 < excess90 x y * Z := Nat.pos_of_dvd_of_pos hmass hp
  have hz0 : 0 < Z := Nat.pos_of_mul_pos_left hmass0
  have hstrict := Nat.mul_lt_mul_of_pos_right (hu h) (Nat.pow_pos (n:=3) hz0)
  apply Nat.lt_of_mul_lt_mul_left (a:=y+1)
  apply hstrict.trans
  rw [mul_assoc (15147000*(x+1)), mul_left_comm (y+1) (15147000*(x+1)), ←pow_succ']
  exact Nat.mul_lt_mul_of_pos_left hv (by positivity)

end Stage91
#print axioms Stage91.localWeighted91
#print axioms Stage91.massWeighted91
#print axioms Stage91.control91
