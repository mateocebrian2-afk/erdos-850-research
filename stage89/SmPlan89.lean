import Plan80

namespace Stage89
open Stage80
set_option maxHeartbeats 0
set_option exponentiation.threshold 8000

/- Rational plans for the four ranges below w = 6250.
   Each gap and each rounded parameter is verified by Lean. -/
theorem sm1260v9_89 (t : ℕ) (w : ℝ) (hw : 1260≤w) (hw' : w≤1400) (htw : 9*w≤t) :
    feasible80 t w 7000000001 := by
  refine rationalPlan80 t 42 26 223 1260 1400 5377 1817 9 w 7000000001
    (2541/50) (510479/10000) (180373/100000) (105259/100000) (38757/25000) (93173679/50000) (2209569250315653/500)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem sm1260v16_89 (t : ℕ) (w : ℝ) (hw : 1260≤w) (hw' : w≤1400) (htw : 16*w≤t) :
    feasible80 t w 28000000001 := by
  refine rationalPlan80 t 45 26 367 1260 1400 5638 1922 16 w 28000000001
    (549/10) (34406/625) (185339/100000) (113511/100000) (81489/50000) (104749413/50000) (18163222000648687/1000)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem sm1400v9_89 (t : ℕ) (w : ℝ) (hw : 1400≤w) (hw' : w≤1800) (htw : 9*w≤t) :
    feasible80 t w 36000000001 := by
  refine rationalPlan80 t 44 27 234 1400 1800 5728 1835 9 w 36000000001
    (1342/25) (5390941/100000) (181767/100000) (103897/100000) (154757/100000) (51102981/25000) (3680781750102244/125)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem sm1800v9_89 (t : ℕ) (w : ℝ) (hw : 1800≤w) (hw' : w≤6250) (htw : 9*w≤t) :
    feasible80 t w 125000000001 := by
  refine rationalPlan80 t 50 30 263 1800 6250 6191 1880 9 w 125000000001
    (123/2) (1234677/20000) (185679/100000) (102833/100000) (155891/100000) (6595537/2500) (72530859375580247/200)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

end Stage89
