import Cheb32
namespace Cubic850.N34
open Finset Set Real Momentos26
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Chebyshev coefficients of U_{n-1}, in the same recurrence as du. -/
def uc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, j => if j=0 then 1 else 0
  | n+2, j => (if j=n+1 then 2 else 0)+uc n j
/-- Coefficients of the derivative of U_{n-1}. -/
def dc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | n+2, j => 2*(n+1)*uc (n+1) j+dc n j

theorem uc_expand (n N : ℕ) (hn : n≤N) (x : ℝ) :
    du n x = ∑ j ∈ range N, (uc n j:ℝ)*cheb j x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [du,uc]
  | one =>
    rw [du]
    have hN : 0 ∈ range N := mem_range.mpr (by omega)
    simp only [uc, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,zero_mul, sum_ite_eq',hN,if_true]
    rfl
  | more n h0 h1 =>
    rw [du]
    simp only [uc,Nat.cast_add,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero,add_mul,sum_add_distrib,
      ite_mul,zero_mul]
    have hm : n+1 ∈ range N := mem_range.mpr (by omega)
    rw [sum_ite_eq',if_pos hm,←h0 (by omega)]
theorem dc_expand (n N : ℕ) (hn : n≤N) (x : ℝ) :
    duD n x = ∑ j ∈ range N, (dc n j:ℝ)*cheb j x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [duD,dc]
  | one => simp [duD,dc]
  | more n h0 h1 =>
    rw [duD]
    change 2*((n+1:ℕ):ℝ)*du (n+1) x+duD n x = _
    rw [uc_expand (n+1) N (by omega) x,h0 (by omega)]
    simp only [dc,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,sum_add_distrib,←mul_assoc]
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    ring

noncomputable def polyCoeff {ι : Type*} (deg : ι → ℕ) (lam : ι → ℝ)
    (M : Finset ι) (j : ℕ) : ℝ :=
  ∑ d ∈ M, lam d*(deg d:ℝ)*(dc (deg d) j:ℝ)
noncomputable def curvCost {ι : Type*} (deg : ι → ℕ) (lam : ι → ℝ)
    (M : Finset ι) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, if j=0 then -polyCoeff deg lam M j else |polyCoeff deg lam M j|

theorem combinedSecond {ι : Type*} (deg : ι → ℕ) (lam : ι → ℝ)
    (M : Finset ι) (N : ℕ) (hN : ∀ d ∈ M,deg d≤N) (x : ℝ) :
    (∑ d ∈ M,lam d*((deg d:ℝ)*duD (deg d) x)) =
      ∑ j ∈ range N,polyCoeff deg lam M j*cheb j x := by
  unfold polyCoeff
  calc
    _ = ∑ d ∈ M,∑ j ∈ range N,(lam d*(deg d:ℝ)*(dc (deg d) j:ℝ))*cheb j x := by
      apply sum_congr rfl
      intro d hd
      rw [dc_expand (deg d) N (hN d hd),mul_sum,mul_sum]
      apply sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [sum_mul]

/-- Retain all cancellations in the second derivative, and retain the sign
of its constant coefficient. This is a one-sided bound, as needed for
semiconvexity. -/
theorem combinedSecond_lower {ι : Type*} (deg : ι → ℕ) (lam : ι → ℝ)
    (M : Finset ι) (N : ℕ) (hN : ∀ d ∈ M,deg d≤N) {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    -curvCost deg lam M N ≤ ∑ d ∈ M,lam d*((deg d:ℝ)*duD (deg d) x) := by
  rw [combinedSecond deg lam M N hN]
  unfold curvCost
  rw [←sum_neg_distrib]
  apply sum_le_sum
  intro j hj
  by_cases hj0 : j=0
  · subst j
    simp [cheb]
  · simp only [if_neg hj0]
    have h := abs_mul (polyCoeff deg lam M j) (cheb j x)
    have h' := mul_le_mul_of_nonneg_left (cheb_abs j hx) (abs_nonneg (polyCoeff deg lam M j))
    have h'' := neg_abs_le (polyCoeff deg lam M j*cheb j x)
    linarith only [h,h',h'']

theorem scoreConvexCombined {ι : Type*} (h s : ℝ) (deg : ι → ℕ) (lam : ι → ℝ) (M : Finset ι)
    (N : ℕ) (hN : ∀ d ∈ M,deg d≤N) (a b L U C : ℝ)
    (hz : ∀ x ∈ Icc L U,a*x+b ∈ Icc (-1:ℝ) 1)
    (hC : curvCost deg lam M N*a^2 ≤ C) :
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
  have HH := mul_le_mul_of_nonneg_right (combinedSecond_lower deg lam M N hN (hz x hx)) (sq_nonneg a)
  unfold DD
  rw [←sum_mul]
  linarith only [HH,hC]

end Cubic850.N34
#print axioms Cubic850.N34.scoreConvexCombined
