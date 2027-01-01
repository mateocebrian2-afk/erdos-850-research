import Strip90

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

/-- Decompose the upper entry into the capped and excess factors. -/
theorem split91 (x y : ℕ) : upperPart90 x y * Nat.gcd y (x^5) = y :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left y (x^5))

theorem upperDvd91 (x y : ℕ) : upperPart90 x y ∣ y :=
  ⟨_,(split91 x y).symm⟩

/-- The capped factor is between the gcd and its fifth power in divisibility order. -/
theorem sandwich91 (x y : ℕ) :
    Nat.gcd x y ∣ Nat.gcd y (x^5) ∧ Nat.gcd y (x^5) ∣ (Nat.gcd x y)^5 := by
  constructor
  · rw [Nat.gcd_comm x y]
    exact Nat.gcd_dvd_gcd_of_dvd_right y (dvd_pow_self x (by decide : 5 ≠ 0))
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  have h1 := Nat.gcd_pos_of_pos_left (x^5) hy
  have h2 := Nat.gcd_pos_of_pos_left y hx
  apply (Nat.factorization_le_iff_dvd h1.ne' (by positivity)).mp
  rw [Nat.factorization_gcd hy.ne' (by positivity), Nat.factorization_pow,
    Nat.factorization_pow, Nat.factorization_gcd hx.ne' hy.ne']
  intro p
  simp only [Finsupp.smul_apply, Finsupp.inf_apply, smul_eq_mul]
  omega

/-- Every capped factor divides the fifth power of the common difference. -/
theorem gap91 (x y i : ℕ) : Nat.gcd (y+i) ((x+i)^5) ∣ (y-x)^5 := by
  apply (sandwich91 (x+i) (y+i)).2.trans
  have hd := Nat.dvd_sub (Nat.gcd_dvd_right (x+i) (y+i)) (Nat.gcd_dvd_left (x+i) (y+i))
  rw [show y+i-(x+i)=y-x by omega] at hd
  exact pow_dvd_pow_of_dvd hd 5

theorem adjacent91 (x y : ℕ) :
    (upperPart90 x y).Coprime (upperPart90 (x+1) (y+1)) :=
  Nat.Coprime.of_dvd (upperDvd91 _ _) (upperDvd91 _ _)
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right y))

theorem endpoints91 {x y : ℕ} (h2 : 2 ∣ y → 2 ∣ x) :
    (upperPart90 x y).Coprime (upperPart90 (x+2) (y+2)) := by
  let g := Nat.gcd (upperPart90 x y) (upperPart90 (x+2) (y+2))
  have hl : g ∣ upperPart90 x y := Nat.gcd_dvd_left _ _
  have hr : g ∣ upperPart90 (x+2) (y+2) := Nat.gcd_dvd_right _ _
  have hy := hl.trans (upperDvd91 _ _)
  have hy' := hr.trans (upperDvd91 _ _)
  have two {a : ℕ} (ha : a ∣ y) (hb : a ∣ y+2) : a ∣ 2 :=
    (Nat.dvd_add_right ha).mp hb
  have hg := two hy hy'
  have hx : g ∣ x := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hg with h | h
    · rw [h]; exact one_dvd _
    · rw [h] at hy ⊢
      exact h2 hy
  have square {a b : ℕ} (ha : g ∣ a) (hb : g ∣ b) (he : g ∣ upperPart90 a b) :
      g*g ∣ b := by
    have hu := Nat.dvd_gcd hb (ha.trans (dvd_pow_self a (by decide : 5 ≠ 0)))
    exact (mul_dvd_mul he hu).trans (dvd_of_eq (split91 a b))
  have hs := two (square hx hy hl) (square (dvd_add hx hg) hy' hr)
  change g = 1
  have hh := Nat.le_of_dvd (by decide : 0 < 2) hs
  have hp := Nat.pos_of_dvd_of_pos hg (by decide : 0 < 2)
  nlinarith

/-- Only the parity implication from the first position is required.
    The two endpoints cannot share the factor 2 in their excesses. -/
theorem excessProduct91 {x y : ℕ} (h2 : 2 ∣ y → 2 ∣ x) :
    excess90 x y = upperPart90 x y * upperPart90 (x+1) (y+1) * upperPart90 (x+2) (y+2) := by
  have hm := adjacent91 (x+1) (y+1)
  have hh := (adjacent91 x y).mul_right (endpoints91 h2)
  unfold excess90
  rw [hm.lcm_eq_mul, hh.lcm_eq_mul, mul_assoc]

/-- Joint identity for three consecutive entries. -/
theorem mass91 {x y : ℕ} (h2 : 2 ∣ y → 2 ∣ x) :
    excess90 x y * (Nat.gcd y (x^5) * Nat.gcd (y+1) ((x+1)^5) * Nat.gcd (y+2) ((x+2)^5)) =
      y*(y+1)*(y+2) := by
  rw [excessProduct91 h2]
  calc
    _ = (upperPart90 x y * Nat.gcd y (x^5)) *
        (upperPart90 (x+1) (y+1) * Nat.gcd (y+1) ((x+1)^5)) *
        (upperPart90 (x+2) (y+2) * Nat.gcd (y+2) ((x+2)^5)) := by ring
    _ = _ := by rw [split91,split91,split91]

end Stage91
#print axioms Stage91.sandwich91
#print axioms Stage91.gap91
#print axioms Stage91.excessProduct91
#print axioms Stage91.mass91
