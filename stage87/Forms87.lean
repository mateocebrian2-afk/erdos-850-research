import Budget87

namespace Stage87
open Real Erdos850.N40 Cubic850.N38
set_option maxHeartbeats 800000

/-- An estimate on the unscaled Jacobi polynomial and an estimate on
    the prime product are used only here. -/
theorem normalized87 {n : ℕ} (hn : 300 ≤ n) (hg : (n:ℝ)/5 ≤ log (G n))
    (s : Bool)
    (hj : |(125:ℚ)^n * (if s then padeA 3 n else padeB 3 n).eval (-3/125)| ≤ 3 * 128^n) :
    |(H n s:ℝ)| ≤ exp (6.306*(n:ℝ)) := by
  have hd : 0 < primeD 3 n := by unfold primeD; positivity
  have hp := G_pos n
  have hq : |(H n s:ℚ)| ≤ (primeD 3 n : ℚ) / G n * (3 * 128^n) := by
    rw [H_eval,mul_div_right_comm, mul_assoc, abs_mul,
      abs_of_pos (by positivity : 0 < (primeD 3 n:ℚ) / G n)]
    exact mul_le_mul_of_nonneg_left hj (by positivity)
  have hr := Rat.cast_le (K:=ℝ) |>.mpr hq
  push_cast at hr
  exact hr.trans (budget87 hn hg)

private theorem vanishing87 {u v y n c M : ℕ} (hc : 4200 ≤ c)
    (hn : 14*n ≤ c+28) (hy : 0 < y) (hy3 : y^3 ≤ 2^c*M) (hm : M^50 ≤ 2^c ∨ (21000 ≤ c ∧ M^22 ≤ 2^c))
    (hu : u ≤ 3*y) (hv : v ≤ 3*y)
    (hh : ∀ s, |(H n s:ℝ)| ≤ exp (6.306*(n:ℝ)))
    (hd : (2:ℤ)^c ∣ (u:ℤ)*(5*H n true)+(v:ℤ)*H n false) :
    (u:ℤ)*(5*H n true)+(v:ℤ)*H n false = 0 := by
  by_contra he
  have hl := Int.le_of_dvd (a:=(2:ℤ)^c) (abs_pos.mpr he) (by rwa [dvd_abs])
  have hl' : (2:ℝ)^c ≤ |(u:ℝ)*(5*(H n true:ℝ))+(v:ℝ)*(H n false:ℝ)| := by
    exact_mod_cast hl
  have hu' : (u:ℝ) ≤ 3*y := by exact_mod_cast hu
  have hv' : (v:ℝ) ≤ 3*y := by exact_mod_cast hv
  apply (small87 hc hn hy hy3 hm).not_ge
  refine hl'.trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_mul (5:ℝ),abs_mul (v:ℝ), abs_of_nonneg (Nat.cast_nonneg u),
    abs_of_pos (by norm_num : (0:ℝ)<5),show |(v:ℝ)| = (v:ℝ) from abs_of_nonneg (Nat.cast_nonneg v)]
  have ha := mul_le_mul hu' (mul_le_mul_of_nonneg_left (hh true) (by norm_num : (0:ℝ)≤5))
    (by positivity) (by positivity)
  have hb := mul_le_mul hv' (hh false) (by positivity) (by positivity)
  linarith only [ha,hb]

/-- At least one of the two consecutive linear forms is nonzero. -/
theorem incompatible87 {u v y c M : ℕ} (hc : 4200 ≤ c)
    (hy : 0 < y) (hy3 : y^3 ≤ 2^c*M) (hm : M^50 ≤ 2^c ∨ (21000 ≤ c ∧ M^22 ≤ 2^c))
    (hu0 : 0 < u) (hu : u ≤ 3*y) (hv : v ≤ 3*y)
    (hh : ∀ n : ℕ, 300 ≤ n → ∀ s, |(H n s:ℝ)| ≤ exp (6.306*(n:ℝ)))
    (hd : ∀ n : ℕ, c ≤ 14*n+7 → (2:ℤ)^c ∣ (u:ℤ)*(5*H n true)+(v:ℤ)*H n false) :
    False := by
  let n := c / 14 + 1
  have hn : 300 ≤ n := by dsimp [n]; omega
  have hw : c ≤ 14*n ∧ 14*n ≤ c+14 := by dsimp [n]; omega
  have ha := vanishing87 hc (n:=n) (by omega) hy hy3 hm hu hv
    (hh _ hn) (hd _ (by omega))
  have hb := vanishing87 hc (n:=n+1) (by omega) hy hy3 hm hu hv
    (hh _ (by omega)) (hd _ (by omega))
  apply H_det n
  apply mul_left_cancel₀ (by positivity : (u:ℤ) ≠ 0)
  linear_combination H (n+1) false * ha - H n false * hb

end Stage87
