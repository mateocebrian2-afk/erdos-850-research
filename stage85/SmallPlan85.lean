import Plan80

namespace Stage85
open Real Stage80
set_option maxHeartbeats 0
set_option exponentiation.threshold 11000

/-- Two rational plans for smaller primes. The count k is rounded
    under t ≥ 9w, replacing the large-prime threshold t ≥ 31w. -/
theorem smallPlan85 (t : ℕ) (w : ℝ) (hw : 1260 ≤ w)
    (htop : w ≤ 2000000000000000) (htw : 9*w ≤ t) :
    feasible80 t w 40000001 := by
  rcases le_total w 6000 with h|h
  · refine rationalPlan80 t 43 24 219 1260 6000 4710 1818 9 w 40000001
      (258/5) (2591781/50000) (99401/50000) (98649/100000) (159587/100000) (194715807/100000) (11928120298203/100)
      ?_ ?_ ?_ ?_ ?_ hw h htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
  · refine rationalPlan80 t 92 51 489 6000 2000000000000000 9610 2107 9 w 40000001
      (552/5) (11062577/100000) (199207/100000) (47007/50000) (156969/100000) (177878503/20000) 39841400996035000000000
      ?_ ?_ ?_ ?_ ?_ h htop htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num

end Stage85
#print axioms Stage85.smallPlan85
