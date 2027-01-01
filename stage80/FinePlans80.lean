import Plan80

/- Generated with makeFine80.py. Each certificate is verified in Lean. -/
namespace Stage80
set_option maxHeartbeats 0
set_option exponentiation.threshold 8000

theorem plan940v31 (t : ℕ) (w : ℝ) (hw : 940≤w) (hw' : w≤1000) (htw : 31*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 511000000000 ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨(25550000047/47),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t 40 22 592 940 1000 4852 1989 31 w (25550000047/47)
    (246/5) (4928311/100000) (7543/4000) (4609/4000) (82819/50000) (162894953/100000) (256281449939523/1000)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem plan940v1000 (t : ℕ) (w : ℝ) (hw : 940≤w) (hw' : w≤1000) (htw : 1000*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 3220000000000 ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨(161000000047/47),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t 42 22 18049 940 1000 5194 2629 1000 w (161000000047/47)
    (1302/25) (5208289/100000) (95571/50000) (121771/100000) (5356/3125) (88228767/50000) (327381510733869/200)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem plan1040v31 (t : ℕ) (w : ℝ) (hw : 1040≤w) (hw' : w≤1128) (htw : 31*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 4453000000000 ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨(55662500013/13),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t 42 23 619 1040 1128 5256 2006 31 w (55662500013/13)
    (1302/25) (2608207/50000) (94697/50000) (57627/50000) (166029/100000) (179596483/100000) (285854276417723/125)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem plan1040v1000 (t : ℕ) (w : ℝ) (hw : 1040≤w) (hw' : w≤1128) (htw : 1000*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 28060000000000 ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨(350750000013/13),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t 45 24 18789 1040 1128 5594 2649 1000 w (350750000013/13)
    (1107/20) (1107059/20000) (9387/5000) (127627/100000) (87067/50000) (202579521/100000) (14284342315914043/1000)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem plan1080v31 (t : ℕ) (w : ℝ) (hw : 1080≤w) (hw' : w≤1128) (htw : 31*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 15403000000000 ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨(385075000027/27),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t 43 24 633 1080 1128 5475 2014 31 w (385075000027/27)
    (5289/100) (1324339/25000) (4649/2500) (117617/100000) (166141/100000) (94160901/50000) (7479114909413297/1000)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem plan1080v1000 (t : ℕ) (w : ℝ) (hw : 1080≤w) (hw' : w≤1128) (htw : 1000*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 56580000000000 ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨(471500000009/9),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t 46 24 19088 1080 1128 5721 2656 1000 w (471500000009/9)
    (2829/50) (5658297/100000) (47977/25000) (125631/100000) (174491/100000) (211683137/100000) (3543981028400981/125)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem plan1110v31 (t : ℕ) (w : ℝ) (hw : 1110≤w) (hw' : w≤1128) (htw : 31*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 15403000000000 ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨(1540300000111/111),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t 44 24 635 1110 1128 5474 2019 31 w (1540300000111/111)
    (1353/25) (5420523/100000) (190263/100000) (117099/100000) (167707/100000) (98586993/50000) (930670179006257/125)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem plan1110v1000 (t : ℕ) (w : ℝ) (hw : 1110≤w) (hw' : w≤1128) (htw : 1000*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 97060000000000 ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨(9706000000111/111),by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t 46 24 19460 1110 1128 5815 2659 1000 w (9706000000111/111)
    (1426/25) (2852147/50000) (5997/3125) (123229/100000) (5399/3125) (211680931/100000) (47320621907568197/1000)
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

end Stage80
