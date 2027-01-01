import Plan80

/-!
Numerical witnesses for the ternary determinant.
Each inequality, including the logarithmic estimates via rational powers,
is certified by rationalPlan80 and exact arithmetic.
-/
namespace Stage87
open Stage80
set_option maxHeartbeats 0
set_option exponentiation.threshold 8000

theorem plan87 (t : ℕ) (w : ℝ) (hw : 266 ≤ w) (htop : w ≤ 6250) (htw : 9*w ≤ t) :
    feasible80 t w 420 := by
  rcases le_total w 269 with h|h269
  · refine rationalPlan80 t 19 12 105 266 269 1998 1532 9 w 420
      (114/5) (460343/20000) (176429/100000) (25869/25000) (15199/10000) (19027147/50000) (12458093/250)
      ?_ ?_ ?_ ?_ ?_ hw h htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
  rcases le_total w 290 with h|h290
  · refine rationalPlan80 t 19 12 105 269 290 2012 1532 9 w 420
      (2299/100) (72528/3125) (176429/100000) (4127/4000) (75893/50000) (19027147/50000) (53722631/1000)
      ?_ ?_ ?_ ?_ ?_ h269 h htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
  rcases le_total w 400 with h|h400
  · refine rationalPlan80 t 20 12 106 290 400 2080 1543 9 w 420
      (123/5) (310401/12500) (37107/20000) (102397/100000) (31107/20000) (263442/625) (779247/10)
      ?_ ?_ ?_ ?_ ?_ h290 h htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
  refine rationalPlan80 t 23 15 129 400 6250 2573 1605 9 w 420
    (2783/100) (1402287/50000) (171163/100000) (52469/50000) (150589/100000) (27919103/50000) (280814297/250)
    ?_ ?_ ?_ ?_ ?_ h400 htop htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

end Stage87
#print axioms Stage87.plan87
