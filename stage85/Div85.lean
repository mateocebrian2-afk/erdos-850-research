import Gap85

namespace Stage85
open Real
set_option maxHeartbeats 1300000

/-- Two distinct positive integers cannot have a positive logarithmic gap
    smaller than the reciprocal of the larger one. -/
private theorem integerGap85 {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (h : 0 < log A - log B) :
    exp (-log A) ≤ log A - log B := by
  have ha : 0 < (A:ℝ) := by exact_mod_cast hA
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  have hlt : B < A := by exact_mod_cast (log_lt_log_iff hb ha).mp (sub_pos.mp h)
  have hsep : (B:ℝ)+1 ≤ A := by exact_mod_cast (show B+1 ≤ A by omega)
  have he := add_one_le_exp (log B - log A)
  rw [exp_sub, exp_log hb, exp_log ha] at he
  rw [exp_neg, exp_log ha, ←one_div]
  apply (div_le_iff₀ ha).mpr
  linarith only [hsep, (le_div_iff₀ ha).mp he]

/-- Divide all three exponents by a common divisor. A divisor at
    least four would violate the integer gap bound. -/
theorem gcd85 {p d M E T : ℕ} (H : Narrow85 p d M E T) :
    Nat.gcd M (Nat.gcd E T) ≤ 3 := by
  by_contra! hbad
  let g := Nat.gcd M (Nat.gcd E T)
  have hg : 4 ≤ g := hbad
  have hg' : (4:ℝ) ≤ g := by exact_mod_cast hg
  have hgm : g ∣ M := Nat.gcd_dvd_left _ _
  have hge : g ∣ E := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hgt : g ∣ T := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨m,hm⟩ := hgm
  obtain ⟨e,he⟩ := hge
  obtain ⟨t,ht⟩ := hgt
  let A := p^m
  let B := 2^e*3^t
  have hp := H.hp.pos
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have heq : (M:ℝ)*log p-E*log 2-T*log 3 = g*(log A-log B) := by
    unfold A B
    rw [hm,he,ht]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    ring
  have hpos := H.pos
  have hgap := H.gap
  rw [heq] at hpos hgap
  have hAB : 0<log A-log B := pos_of_mul_pos_right hpos (Nat.cast_nonneg _)
  have hm4 : 4*m ≤ d := (Nat.mul_le_mul_right m hg).trans (hm.symm.le.trans H.mhi)
  have hm' : (4:ℝ)*m ≤ d := by exact_mod_cast hm4
  have hpl := H.hpL
  have hu : -0.3*d*log p ≤ -log A := by
    unfold A
    push_cast
    rw [log_pow]
    linarith only [mul_le_mul_of_nonneg_right hm' (by linarith only [hpl] : 0 ≤ log p),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (by linarith only [hpl] : 0 ≤ log p)]
  exact (not_lt_of_ge ((exp_le_exp.mpr hu).trans ((integerGap85 ha hb hAB).trans
    (le_mul_of_one_le_left hAB.le (by linarith only [hg']))))) hgap

end Stage85
#print axioms Stage85.gcd85

