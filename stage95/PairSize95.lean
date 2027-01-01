import Forms95

namespace Stage95
set_option maxHeartbeats 2400000

/- Of the terms other than the main term -20 a^5 b^3, only h²b⁶
   needs the full leading scale. In the indicated range 256 L b ≤ a²,
   hence b⁶ ≤ a⁵ b³. -/
private theorem windowF {a b h L : ℤ} (hL : 1 ≤ L) (ha : 2^27*L^3 ≤ a)
    (hb' : 2048*L^2*a < b) (hu : b^2 < 256*L*a^3) (hh : h=1 ∨ h=2) :
    0 < -f95 a b h ∧ 64*L^2*(-f95 a b h) < a^4*b^4 := by
  have hL0 : 0 < L := by omega
  have hL2 : 1 ≤ L^2 := one_le_pow₀ hL
  have hL3 : L ≤ L^3 := by simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 3)
  have haL : 2^27*L ≤ a := (mul_le_mul_of_nonneg_left hL3 (by decide : (0:ℤ) ≤ 2^27)).trans ha
  have ha0 : 0 < a := by omega
  have hb : 2048*a < b := by linarith only [hb',mul_le_mul_of_nonneg_right hL2 ha0.le]
  have hb0 : 0 < b := by omega
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hab : a ≤ b := by omega
  have h256 : 256*L*b ≤ a^2 := by
    have e : (256*L*b)^2 ≤ (a^2)^2 := by
      calc
        _ = (256*L)^2*b^2 := by rw [mul_pow]
        _ ≤ (256*L)^2*(256*L*a^3) := mul_le_mul_of_nonneg_left hu.le (by positivity)
        _ = 256^3*L^3*a^3 := by ring
        _ ≤ a*a^3 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        _ = _ := by ring
    nlinarith
  have hba : b ≤ a^2 := by linarith only [h256,hb0,mul_le_mul_of_nonneg_right hL hb0.le]
  have h6 : b^6 ≤ a^5*b^3 := by
    calc
      _ = b^2*b^4 := by ring
      _ ≤ 256*L*a^3*b^4 := mul_le_mul_of_nonneg_right hu.le (by positivity)
      _ = 256*L*b*(a^3*b^3) := by ring
      _ ≤ a^2*(a^3*b^3) := mul_le_mul_of_nonneg_right h256 (by positivity)
      _ = _ := by ring
  have h5 : a*b^5 ≤ 256*L*a^4*b^3 := by
    linarith only [mul_le_mul_of_nonneg_right hu.le (show 0 ≤ a*b^3 by positivity)]
  have h4 : a^2*b^4 ≤ a^4*b^3 := by
    linarith only [mul_le_mul_of_nonneg_right hba (show 0 ≤ a^2*b^3 by positivity)]
  have b1 (i j : ℕ) (hi : i≤4) (hj : j≤3) :
      a^i*b^j ≤ a^4*b^3 :=
    mul_le_mul (pow_le_pow_right₀ ha1 hi) (pow_le_pow_right₀ hb1 hj)
      (by positivity) (by positivity)
  have p8 := mul_le_mul_of_nonneg_left hab (show 0 ≤ a^7 by positivity)
  have p7 := mul_le_mul_of_nonneg_left hab (show 0 ≤ a^6*b by positivity)
  have p6 := mul_le_mul_of_nonneg_right hb.le (show 0 ≤ a^5*b^2 by positivity)
  have p5 := mul_le_mul_of_nonneg_right (show (2^27:ℤ) ≤ a by omega) (show 0 ≤ a^4*b^3 by positivity)
  have l : 0 < -f95 a b h := by
    unfold f95
    rcases hh with rfl|rfl <;>
      linarith only [h6,h4,p8,p7,p6,p5,
        show 0 < a^7*b by positivity,
        b1 4 2 (by decide) (by decide),
        mul_le_mul_of_nonneg_right ha1 (show 0 ≤ a*b^4 by positivity),
        mul_le_mul_of_nonneg_right ha1 (show 0 ≤ a^5*b^2 by positivity),
        show 0 < a^4*b^3 by positivity,
        show 0 < a^6*b by positivity, show 0 < a^5*b by positivity,
        show 0 < a^3*b^3 by positivity, show 0 < a^3*b^2 by positivity,
        show 0 < a^2*b^3 by positivity, show 0 < a^2*b^2 by positivity,
        show 0 < a*b^5 by positivity]
  refine ⟨l,?_⟩
  have p5L := mul_le_mul_of_nonneg_right haL (show 0 ≤ a^4*b^3 by positivity)
  have high : -f95 a b h < 32*a^5*b^3 := by
    unfold f95
    rcases hh with rfl|rfl <;>
      linarith only [p5L,p5,p6,p7,h5,
        show 0 < a^6*b^2 by positivity, show 0 < a^5*b^2 by positivity,
        b1 3 3 (by decide) (by decide), b1 3 2 (by decide) (by decide),
        b1 2 3 (by decide) (by decide), b1 2 2 (by decide) (by decide),
        mul_le_mul_of_nonneg_right hb1 (show 0 ≤ a^6*b by positivity),
        mul_le_mul_of_nonneg_right hb1 (show 0 ≤ a^5*b by positivity),
        mul_le_mul_of_nonneg_right ha1 (show 0 ≤ a^5*b^2 by positivity),
        show 0 < a^8 by positivity, show 0 < a^4*b^2 by positivity,
        show 0 < a^2*b^4 by positivity, show 0 < a*b^4 by positivity,
        show 0 < b^6 by positivity, show 0 < a^4*b^3 by positivity]
  calc
    _ < 64*L^2*(32*a^5*b^3) := mul_lt_mul_of_pos_left high (by positivity)
    _ = 2048*L^2*a*(a^4*b^3) := by ring
    _ < b*(a^4*b^3) := mul_lt_mul_of_pos_right hb' (by positivity)
    _ = _ := by ring

/-- Uniform in the common slack L. -/
theorem sizeScaled95 {a b h L : ℕ} (hL : 1 ≤ L) (ha : 2^27*L^8 ≤ a)
    (hb : 2048*L^2*a < b) (hu : b^2 < 256*L*a^3) (hh : h=1 ∨ h=2) :
    0 < -f95 a b h ∧ 64*(L:ℤ)^2*(-f95 a b h) < (a:ℤ)^4*b^4 := by
  have hA := (Nat.mul_le_mul_left (2^27) (Nat.pow_le_pow_right hL (by decide : 3≤8))).trans ha
  exact windowF (by exact_mod_cast hL) (by exact_mod_cast hA)
    (by exact_mod_cast hb) (by exact_mod_cast hu) (by omega)

theorem sizeF95 {a b h : ℕ} (ha : 2^27 ≤ a) (hb : 2048*a < b)
    (hu : b^2 < 256*a^3) (hh : h=1 ∨ h=2) :
    0 < -f95 a b h ∧ 64*(-f95 a b h) < (a:ℤ)^4*b^4 := by
  simpa using sizeScaled95 (a:=a) (b:=b) (L:=1) (by decide)
    (by simpa using ha) (by simpa using hb) (by simpa using hu) hh

end Stage95
#print axioms Stage95.sizeScaled95
#print axioms Stage95.sizeF95
