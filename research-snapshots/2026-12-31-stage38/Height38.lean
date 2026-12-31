import Mathlib.Tactic
namespace Cubic850.N38

/-- The prior coupled logarithmic bound, expressed without transcendental
    operations. Here L = log q, T = t log 3, C = c log 2. -/
theorem quinticHeight {L T C Y : ℝ} (hT : T≤L) (hY : Y≤L+T/5)
    (hC : 5*L+T/2≤C) : 55*Y≤12*C := by linarith

theorem septicHeight {L T C Y : ℝ} (hT : T≤L) (hY : Y≤L+T/7)
    (hC : 7*L+T/2≤C) : 105*Y≤16*C := by linarith

/-- The exponent 5/2 is already enough for Ridout's qualitative finiteness.
    Ridout's theorem itself is not imported or assumed here. -/
theorem quinticRothMargin {C Y : ℝ} (hC : 0<C) (hY : 55*Y≤12*C) :
    (5/2)*Y<C := by linarith

theorem septicRothMargin {C Y : ℝ} (hC : 0<C) (hY : 105*Y≤16*C) :
    (5/2)*Y<C := by linarith

end Cubic850.N38
#print axioms Cubic850.N38.quinticHeight
#print axioms Cubic850.N38.septicHeight
#print axioms Cubic850.N38.quinticRothMargin
#print axioms Cubic850.N38.septicRothMargin
