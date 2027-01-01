import Plan80

namespace Stage90
open Stage80
set_option maxHeartbeats 0
set_option exponentiation.threshold 8000

/- Exact rational witnesses for the determinant at log p ≥ 17.
   Each gap and all rounding constraints are checked in Lean. -/
theorem sm300v15_90 (t : ℕ) (w : ℝ) (hw : 300≤w) (hw' : w≤1260) (htw : 15*w≤t) :
    feasible80 t w 481 := by
  refine rationalPlan80 t 21 13 177 300 1260 2305 1647 15 w 481
    (2541/100) (638839/25000) (173403/100000) (27601/25000) (155439/100000) (5704873/12500) (65682889/250)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem sm920v15_90 (t : ℕ) (w : ℝ) (hw : 920≤w) (hw' : w≤960) (htw : 15*w≤t) :
    feasible80 t w 350000001 := by
  refine rationalPlan80 t 38 22 295 920 960 4760 1850 15 w 350000001
    (2337/50) (937969/20000) (185609/100000) (112033/100000) (40519/25000) (149635907/100000) (77955780222731/500)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem sm920v18_90 (t : ℕ) (w : ℝ) (hw : 920≤w) (hw' : w≤960) (htw : 18*w≤t) :
    feasible80 t w 470000001 := by
  refine rationalPlan80 t 38 22 354 920 960 4812 1884 18 w 470000001
    (2337/50) (1171801/25000) (91731/50000) (11197/10000) (32211/20000) (74383973/50000) (206945136440309/1000)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem sm920v24_90 (t : ℕ) (w : ℝ) (hw : 920≤w) (hw' : w≤960) (htw : 24*w≤t) :
    feasible80 t w 630000001 := by
  refine rationalPlan80 t 39 22 460 920 960 4868 1937 24 w 630000001
    (4797/100) (4807429/100000) (185751/100000) (57421/50000) (82047/50000) (155643511/100000) (280855512445803/1000)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem sm960v15_90 (t : ℕ) (w : ℝ) (hw : 960≤w) (hw' : w≤1000) (htw : 15*w≤t) :
    feasible80 t w 650000001 := by
  refine rationalPlan80 t 38 22 308 960 1000 4881 1858 15 w 650000001
    (2337/50) (586147/12500) (37013/20000) (2147/2000) (79311/50000) (149416463/100000) (300730625462663/1000)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem sm1000v15_90 (t : ℕ) (w : ℝ) (hw : 1000≤w) (hw' : w≤1260) (htw : 15*w≤t) :
    feasible80 t w 830000001 := by
  refine rationalPlan80 t 39 23 315 1000 1260 4966 1867 15 w 830000001
    (2379/50) (954621/20000) (181947/100000) (54839/50000) (79389/50000) (157503593/100000) (237850216036567/500)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

end Stage90
