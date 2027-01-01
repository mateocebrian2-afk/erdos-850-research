import Plan82

/- Generated with makePlans82.py. Each certificate is verified in Lean. -/
namespace Stage82
set_option maxHeartbeats 0
set_option exponentiation.threshold 8000

theorem plan606v31 (t : ℕ) (w : ℝ) (hw : 606≤w) (hw' : w≤856) (htw : 31*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 21900000000 ≤ (L-1)*w ∧ feasible82 t w L := by
  refine ⟨(3650000101/101),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan82 t 37 22 576 606 856 4365 1969 31 w (3650000101/101)
    (814/25) (3261653/100000) (87303/50000) (7393/6250) (63121/50000) (27887837/20000) (18414758196853/1000)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem plan665v100 (t : ℕ) (w : ℝ) (hw : 665≤w) (hw' : w≤856) (htw : 100*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 219000000000 ≤ (L-1)*w ∧ feasible82 t w L := by
  refine ⟨(43800000133/133),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan82 t 41 23 1822 665 856 4786 2201 100 w (43800000133/133)
    (3649/100) (3651003/100000) (5641/3125) (31539/25000) (131507/100000) (42276939/25000) (179700156977459/1000)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem plan720v1000 (t : ℕ) (w : ℝ) (hw : 720≤w) (hw' : w≤856) (htw : 1000*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 1200000000000 ≤ (L-1)*w ∧ feasible82 t w L := by
  refine ⟨(5000000003/3),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan82 t 44 24 18181 720 856 5095 2639 1000 w (5000000003/3)
    (198/5) (1980109/50000) (22947/12500) (131893/100000) (26937/20000) (193678047/100000) (238990364362971/250)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

end Stage82
