import Plan76

/- Generated with makeCaps78.py. Each certificate is verified in Lean. -/
namespace Stage78
open Stage76
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500

theorem cap1128 (t : ℕ) (w : ℝ) (hw : 1128≤w) (hw' : w≤1164) (htw : 31*w≤t) :
    feasible76 t w 1055000001 := by
  refine rationalPlan76 t 42 26 832 1128 1164 4979 2060 w 1055000001
    (131404/3125) (166587/100000) (96851/100000) (142933/100000) (179084513/100000) (511430419834769/1000)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem cap1164 (t : ℕ) (w : ℝ) (hw : 1164≤w) (hw' : w≤1188) (htw : 31*w≤t) :
    feasible76 t w (495850000291/291) := by
  refine rationalPlan76 t 43 27 839 1164 1188 5069 2066 w (495850000291/291)
    (2152503/50000) (32877/20000) (9979/10000) (4498/3125) (46950281/25000) (415954635437411/500)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem cap1188 (t : ℕ) (w : ℝ) (hw : 1188≤w) (hw' : w≤1212) (htw : 31*w≤t) :
    feasible76 t w (694190000297/297) := by
  refine rationalPlan76 t 45 28 818 1188 1212 5133 2070 w (694190000297/297)
    (4505379/100000) (20777/12500) (2653/2500) (37301/25000) (205886059/100000) (235433009980323/200)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem cap1212 (t : ℕ) (w : ℝ) (hw : 1212≤w) (hw' : w≤1224) (htw : 31*w≤t) :
    feasible76 t w (297510000101/101) := by
  refine rationalPlan76 t 43 27 873 1212 1224 5175 2074 w (297510000101/101)
    (4304811/100000) (32837/20000) (47917/50000) (141129/100000) (37537369/20000) (739954647830411/500)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem cap1224 (t : ℕ) (w : ℝ) (hw : 1224≤w) (hw' : w≤1236) (htw : 31*w≤t) :
    feasible76 t w (545435000153/153) := by
  refine rationalPlan76 t 43 28 882 1224 1236 5206 2075 w (545435000153/153)
    (2152381/50000) (158447/100000) (98413/100000) (14029/10000) (187761367/100000) (174539638535921/100)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem cap1236 (t : ℕ) (w : ℝ) (hw : 1236≤w) (hw' : w≤1248) (htw : 31*w≤t) :
    feasible76 t w (1289210000309/309) := by
  refine rationalPlan76 t 44 28 870 1236 1248 5241 2077 w (1289210000309/309)
    (4404943/100000) (162201/100000) (3989/4000) (1429/1000) (98320167/50000) (1055706783060801/500)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem cap1248 (t : ℕ) (w : ℝ) (hw : 1248≤w) (hw' : w≤1300) (htw : 31*w≤t) :
    feasible76 t w (61981250013/13) := by
  refine rationalPlan76 t 44 28 879 1248 1300 5273 2079 w (61981250013/13)
    (1101223/25000) (162149/100000) (19753/20000) (4444/3125) (196608811/100000) (502509885417897/200)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem cap1300 (t : ℕ) (w : ℝ) (hw : 1300≤w) (hw' : w≤1600) (htw : 31*w≤t) :
    feasible76 t w (59502000013/13) := by
  refine rationalPlan76 t 42 27 959 1300 1600 5301 2087 w (59502000013/13)
    (1051069/25000) (4998/3125) (4363/5000) (66707/50000) (178815763/100000) (732039374929167/250)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

def cutoff78 (u : ℕ) : ℕ :=
  if u≤3 then 1128 else if u≤5 then 1164 else if u≤7 then 1188 else
  if u≤9 then 1212 else if u≤11 then 1224 else if u≤13 then 1236 else 1248

theorem capPlans78 (t u : ℕ) (w : ℝ) (hu : u≤15)
    (hw : (cutoff78 u:ℝ)≤w) (hw' : w≤1600) (htw : 31*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 396680000000*(u:ℝ) ≤ (L-1)*w ∧ feasible76 t w L := by
  have hw0 : 1128 ≤ w := by
    refine le_trans ?_ hw
    exact_mod_cast (show 1128 ≤ cutoff78 u by unfold cutoff78; split_ifs <;> omega)
  have h1128 := hw0
  rcases le_or_gt 1164 w with h1164|h1164
  case inr =>
    have hu' : u≤3 := by
      have hc : cutoff78 u < 1164 := by exact_mod_cast hw.trans_lt h1164
      unfold cutoff78 at hc
      split_ifs at hc <;> omega
    refine ⟨1055000001,by norm_num,?_,cap1128 t w h1128 h1164.le htw⟩
    linarith only [h1128,show (u:ℝ)≤3 by exact_mod_cast hu']
  rcases le_or_gt 1188 w with h1188|h1188
  case inr =>
    have hu' : u≤5 := by
      have hc : cutoff78 u < 1188 := by exact_mod_cast hw.trans_lt h1188
      unfold cutoff78 at hc
      split_ifs at hc <;> omega
    refine ⟨(495850000291/291),by norm_num,?_,cap1164 t w h1164 h1188.le htw⟩
    linarith only [h1164,show (u:ℝ)≤5 by exact_mod_cast hu']
  rcases le_or_gt 1212 w with h1212|h1212
  case inr =>
    have hu' : u≤7 := by
      have hc : cutoff78 u < 1212 := by exact_mod_cast hw.trans_lt h1212
      unfold cutoff78 at hc
      split_ifs at hc <;> omega
    refine ⟨(694190000297/297),by norm_num,?_,cap1188 t w h1188 h1212.le htw⟩
    linarith only [h1188,show (u:ℝ)≤7 by exact_mod_cast hu']
  rcases le_or_gt 1224 w with h1224|h1224
  case inr =>
    have hu' : u≤9 := by
      have hc : cutoff78 u < 1224 := by exact_mod_cast hw.trans_lt h1224
      unfold cutoff78 at hc
      split_ifs at hc <;> omega
    refine ⟨(297510000101/101),by norm_num,?_,cap1212 t w h1212 h1224.le htw⟩
    linarith only [h1212,show (u:ℝ)≤9 by exact_mod_cast hu']
  rcases le_or_gt 1236 w with h1236|h1236
  case inr =>
    have hu' : u≤11 := by
      have hc : cutoff78 u < 1236 := by exact_mod_cast hw.trans_lt h1236
      unfold cutoff78 at hc
      split_ifs at hc <;> omega
    refine ⟨(545435000153/153),by norm_num,?_,cap1224 t w h1224 h1236.le htw⟩
    linarith only [h1224,show (u:ℝ)≤11 by exact_mod_cast hu']
  rcases le_or_gt 1248 w with h1248|h1248
  case inr =>
    have hu' : u≤13 := by
      have hc : cutoff78 u < 1248 := by exact_mod_cast hw.trans_lt h1248
      unfold cutoff78 at hc
      split_ifs at hc <;> omega
    refine ⟨(1289210000309/309),by norm_num,?_,cap1236 t w h1236 h1248.le htw⟩
    linarith only [h1236,show (u:ℝ)≤13 by exact_mod_cast hu']
  rcases le_or_gt 1300 w with h1300|h1300
  case inr =>
    have hu' : u≤15 := by
      exact hu
    refine ⟨(61981250013/13),by norm_num,?_,cap1248 t w h1248 h1300.le htw⟩
    linarith only [h1248,show (u:ℝ)≤15 by exact_mod_cast hu']
  rcases le_or_gt 1600 w with h1600|h1600
  case inr =>
    have hu' : u≤15 := by
      exact hu
    refine ⟨(59502000013/13),by norm_num,?_,cap1300 t w h1300 h1600.le htw⟩
    linarith only [h1300,show (u:ℝ)≤15 by exact_mod_cast hu']
  refine ⟨(59502000013/13),by norm_num,?_,cap1300 t w h1300 hw' htw⟩
  linarith only [h1300,show (u:ℝ)≤15 by exact_mod_cast hu]

end Stage78
#print axioms Stage78.capPlans78
