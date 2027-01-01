import Plan76
namespace Stage78
open Stage76
set_option maxHeartbeats 0
set_option exponentiation.threshold 6200

theorem global1502 (t : ℕ) (w : ℝ) (hw : 1502≤w) (hw' : w≤1520) (htw : 31*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 147000000000000 ≤ (L-1)*w ∧ feasible76 t w L := by
  refine ⟨(73500000000751/751),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan76 t 50 31 931 1502 1520 5865 2113 w (73500000000751/751)
    (312829/6250) (166661/100000) (103251/100000) (73689/50000) (254077361/100000) (61981913848835709/1000)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem global1520 (t : ℕ) (w : ℝ) (hw : 1520≤w) (hw' : w≤1860) (htw : 31*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 147000000000000 ≤ (L-1)*w ∧ feasible76 t w L := by
  refine ⟨(1837500000019/19),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan76 t 51 32 923 1520 1860 5898 2115 w (1837500000019/19)
    (2552709/50000) (164901/100000) (10743/10000) (3739/2500) (264519929/100000) (7415663062576679/100)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

end Stage78
#print axioms Stage78.global1502
#print axioms Stage78.global1520
