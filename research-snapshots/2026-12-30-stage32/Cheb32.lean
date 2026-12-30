import ScoreFin28
namespace Cubic850.Momentos26
open Real Set Finset
set_option maxHeartbeats 1500000

/-- U_{n-1}, in a form that exposes its nonnegative Chebyshev coefficients. -/
noncomputable def du : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun _ => 1
  | n+2 => fun x => 2*cheb (n+1) x + du n x

theorem du_rec (n : ℕ) (x : ℝ) :
    du (n+2) x = 2*x*du (n+1) x-du n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [du,cheb]
  | one => simp [du,cheb]; ring
  | more n h0 h1 =>
    have H0 : du (n+2) x = 2*cheb (n+1) x+du n x := rfl
    have H1 : du (n+3) x = 2*cheb (n+2) x+du (n+1) x := rfl
    have H2 : du (n+4) x = 2*cheb (n+3) x+du (n+2) x := rfl
    have hc : cheb (n+3) x = 2*x*cheb (n+2) x-cheb (n+1) x := rfl
    -- use the original two-step recurrence on the smaller pair
    change du (n+4) x = 2*x*du (n+3) x-du (n+2) x
    rw [H1,H2,hc]
    linarith only [h0,H0]

theorem cheb_deriv_any (n : ℕ) (x : ℝ) :
    HasDerivAt (cheb n) ((n:ℝ)*du n x) x := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [cheb,du] using hasDerivAt_const x (c:=(1:ℝ))
  | one => simpa [cheb,du] using hasDerivAt_id x
  | more n h₀ h₁ =>
    have H := (((hasDerivAt_id x).const_mul 2).mul h₁).sub h₀
    change HasDerivAt (cheb (n+2)) _ x at H
    convert H using 1
    have hu := du_rec n x
    have hd : du (n+2) x = 2*cheb (n+1) x+du n x := rfl
    push_cast
    simp only [id_eq]
    nlinarith only [hu,hd,congrArg (fun y : ℝ => (n:ℝ)*y) hu]

theorem du_abs (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |du n x| ≤ (n:ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [du]
  | one => simp [du]
  | more n h₀ h₁ =>
    rw [du]
    have H := abs_add_le (2*cheb (n+1) x) (du n x)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at H
    push_cast
    linarith only [H,h₀,cheb_abs (n+1) hx]

noncomputable def duD : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun _ => 0
  | n+2 => fun x => 2*((n+1:ℕ):ℝ)*du (n+1) x+duD n x

theorem du_deriv_any (n : ℕ) (x : ℝ) :
    HasDerivAt (du n) (duD n x) x := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [du,duD] using hasDerivAt_const x (c:=(0:ℝ))
  | one => simpa [du,duD] using hasDerivAt_const x (c:=(1:ℝ))
  | more n h₀ _ =>
    have H := ((cheb_deriv_any (n+1) x).const_mul 2).add h₀
    convert H using 1 <;> simp only [du,duD] <;> ring

/-- Sharp global second-derivative majorant. No degree cutoff. -/
theorem duD_abs (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |duD n x| ≤ (n:ℝ)*((n:ℝ)^2-1)/3 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [duD]
  | one => norm_num [duD]
  | more n h₀ _ =>
    rw [duD]
    have H := abs_add_le (2*((n+1:ℕ):ℝ)*du (n+1) x) (duD n x)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((n+1:ℕ):ℝ))] at H
    have H' := mul_le_mul_of_nonneg_left (du_abs (n+1) hx) (show (0:ℝ)≤2*((n+1:ℕ):ℝ) by positivity)
    push_cast at H H' ⊢
    linarith! only [H,H',h₀]

theorem cheb_second_abs (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |(n:ℝ)*duD n x| ≤ (n:ℝ)^2*((n:ℝ)^2-1)/3 := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have H := mul_le_mul_of_nonneg_left (duD_abs n hx) (Nat.cast_nonneg (α:=ℝ) n)
  convert H using 1 <;> ring

theorem scoreConvexAny (h s : ℝ) {ι : Type*} (deg : ι → ℕ) (lam : ι → ℝ) (M : Finset ι) (a b L U C : ℝ)
    (hz : ∀ x ∈ Icc L U,a*x+b ∈ Icc (-1:ℝ) 1)
    (hC : ∑ d ∈ M, |lam d| *((deg d:ℝ)^2*((deg d:ℝ)^2-1)/3)*a^2 ≤ C) :
    ConvexOn ℝ (Icc L U) (fun x => polyScoreF h s deg lam M a b x+C*x^2/2) := by
  let D := fun x => h+∑ d ∈ M, lam d*((deg d:ℝ)*du (deg d) (a*x+b)*a)
  let DD := fun x => ∑ d ∈ M, lam d*((deg d:ℝ)*duD (deg d) (a*x+b))*a^2
  have H (x : ℝ) : HasDerivAt (fun y : ℝ => a*y+b) a x := by
    simpa using (((hasDerivAt_id x).const_mul a).add_const b)
  have H₁ (x : ℝ) : HasDerivAt (polyScoreF h s deg lam M a b) (D x) x := by
    unfold polyScoreF D
    have Hlin : HasDerivAt (fun y : ℝ => h*y+s) h x := by simpa using (((hasDerivAt_id x).const_mul h).add_const s)
    exact Hlin.add (by
      apply HasDerivAt.fun_sum
      intro d hd
      exact ((cheb_deriv_any (deg d) (a*x+b)).comp x (H x)).const_mul (lam d))
  have H₂ (x : ℝ) : HasDerivAt D (DD x) x := by
    unfold D DD
    apply HasDerivAt.const_add
    apply HasDerivAt.fun_sum
    intro d hd
    convert ((((du_deriv_any (deg d) (a*x+b)).comp x (H x)).const_mul (deg d:ℝ)).mul_const a).const_mul (lam d) using 1 <;> ring
  apply semiconvex_of_derivs H₁ H₂
  intro x hx
  have H₃ : -(∑ d ∈ M, |lam d| *((deg d:ℝ)^2*((deg d:ℝ)^2-1)/3)*a^2) ≤ DD x := by
    rw [←sum_neg_distrib]
    apply sum_le_sum
    intro d hd
    have H₄ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cheb_second_abs (deg d) (hz x hx)) (abs_nonneg (lam d))) (sq_nonneg a)
    have H₅ := neg_abs_le (lam d*((deg d:ℝ)*duD (deg d) (a*x+b))*a^2)
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a)] at H₅
    -- keep the same grouping of the derivative factor
    linarith only [H₄,H₅]
  linarith only [H₃,hC]

end Cubic850.Momentos26
#print axioms Cubic850.Momentos26.cheb_deriv_any
#print axioms Cubic850.Momentos26.scoreConvexAny
