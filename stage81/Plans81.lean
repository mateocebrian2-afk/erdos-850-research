import Plan80

/- Generated with makePlans81.py. Each certificate is verified in Lean. -/
namespace Stage81
open Stage80
set_option maxHeartbeats 0
set_option exponentiation.threshold 8000

theorem plan400v31 (t : ℕ) (w : ℝ) (hw : 400≤w) (hw' : w≤450) (htw : 31*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 17000000 ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨42501,by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t 26 15 390 400 450 2949 1832 31 w 42501
    (793/25) (1590067/50000) (9/5) (11899/10000) (164497/100000) (17209191/25000) (17212905/2)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem plan716v31 (t : ℕ) (w : ℝ) (hw : 716≤w) (hw' : w≤864) (htw : 31*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 21900000000 ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨(5475000179/179),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t 35 20 519 716 864 4286 1940 31 w (5475000179/179)
    (427/10) (1069557/25000) (11359/6250) (23871/20000) (82761/50000) (124787123/100000) (96058306783/8)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem plan789v100 (t : ℕ) (w : ℝ) (hw : 789≤w) (hw' : w≤864) (htw : 100*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 219000000000 ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨(73000000263/263),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t 38 21 1688 789 864 4695 2173 100 w (73000000263/263)
    (2337/50) (4676769/100000) (45801/25000) (7771/6250) (84887/50000) (1452453/1000) (54919404608507/500)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem plan856v1000 (t : ℕ) (w : ℝ) (hw : 856≤w) (hw' : w≤864) (htw : 1000*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 1200000000000 ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨(150000000107/107),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t 40 21 17258 856 864 5002 2611 1000 w (150000000107/107)
    (248/5) (155009/3125) (47677/25000) (7597/6250) (42761/25000) (160047293/100000) (288735476841479/500)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

end Stage81
