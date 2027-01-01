import Balance95

namespace Stage95

/-- Ratio of the two whole blocks in lowest terms, one side at a time. -/
def ratio95 (x y : ℕ) := block95 x / Nat.gcd (block95 x) (block95 y)

private theorem side {x y : ℕ} (hx : 0 < x) : ratio95 x y ∣ tail95 x y 1 := by
  have hp : 0 < block95 x := by unfold block95; positivity
  have hg : mass95 x y ∣ Nat.gcd (block95 x) (block95 y) := by
    apply Nat.dvd_gcd
    · exact ⟨_,(splitGap95 x y).symm.trans (mul_comm _ _)⟩
    rw [← flipMass95 x y]
    exact ⟨_,(splitGap95 y x).symm.trans (mul_comm _ _)⟩
  apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_pos_of_pos_left _ hp)).mpr
  rw [mul_comm _ (tail95 x y 1)]
  exact (dvd_of_eq (splitGap95 x y).symm).trans (mul_dvd_mul (dvd_refl _) hg)

/-- The right-hand factor in the upper bound uses just the two cubic
    block values and the difference. It does not require D or N. -/
def changed95 (x y k : ℕ) :=
  Nat.gcd (y-x) ((ratio95 x y * ratio95 y x)^k)

theorem upperDvd95 {x y : ℕ} (hx : 0<x) (hxy : x<y) (k : ℕ) :
    tail95 x y 1 * changed95 x y k ∣ block95 x := by
  refine dvd_trans (mul_dvd_mul (dvd_refl _) ?_) (stripBound95 hx hxy k)
  exact Nat.gcd_dvd_gcd_of_dvd_right _ (pow_dvd_pow_of_dvd
    (mul_dvd_mul (side hx) (side (hx.trans hxy))) k)

theorem sandwich95 {x y : ℕ} (hx : 0<x) (hxy : x<y) (k : ℕ) :
    block95 x ≤ 2*(y-x)*tail95 x y 1 ∧
    tail95 x y 1 ≤ block95 x / changed95 x y k := by
  constructor
  · have H := Nat.le_of_dvd (show 0<2*(y-x) by omega) (massGap95 hxy)
    rw [←splitGap95 x y,mul_comm (tail95 x y 1)]
    exact Nat.mul_le_mul_right _ H
  have hc : 0 < changed95 x y k := Nat.gcd_pos_of_pos_left _ (by omega)
  apply (Nat.le_div_iff_mul_le hc).mpr
  exact Nat.le_of_dvd (by unfold block95; positivity) (upperDvd95 hx hxy k)

end Stage95
