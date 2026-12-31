import Inputs69
import RationalPlan69
namespace Stage69
open Cubic850 Real
set_option maxHeartbeats 0
theorem block0 (t d : Nat) (w : ℝ) (hd0 : 149≤d) (hd1 : d≤167)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-21≤w) (hw3 : w≤(d:ℝ)-18+1) (ht : 31*w≤t) :
    feasible21 t w (233/200) ∧ (21:ℝ)≤((233/200)-1)*w := by
  have h0 : (149:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤167 := by exact_mod_cast hd1
  have hLo : (128:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(150:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 10 10 396 45 128 150 176 415 w (233/200) (10023/1000) (513/500) (98/125) (1017/1000) (12598/125) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block1 (t d : Nat) (w : ℝ) (hd0 : 169≤d) (hd1 : d≤215)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-21≤w) (hw3 : w≤(d:ℝ)-18+1) (ht : 31*w≤t) :
    feasible21 t w (571/500) ∧ (21:ℝ)≤((571/500)-1)*w := by
  have h0 : (169:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤215 := by exact_mod_cast hd1
  have hLo : (148:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(198:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 417 59 148 198 189 422 w (571/500) (1378/125) (1027/1000) (41/50) (523/500) (24423/200) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block2 (t d : Nat) (w : ℝ) (hd0 : 167≤d) (hd1 : d≤179)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-35≤w) (hw3 : w≤(d:ℝ)-30+1) (ht : 31*w≤t) :
    feasible21 t w (633/500) ∧ (35:ℝ)≤((633/500)-1)*w := by
  have h0 : (167:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤179 := by exact_mod_cast hd1
  have hLo : (132:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(150:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 10 10 409 49 132 150 180 416 w (633/500) (10023/1000) (41/40) (19/25) (499/500) (20147/200) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block3 (t d : Nat) (w : ℝ) (hd0 : 181≤d) (hd1 : d≤229)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-35≤w) (hw3 : w≤(d:ℝ)-30+1) (ht : 31*w≤t) :
    feasible21 t w (31/25) ∧ (35:ℝ)≤((31/25)-1)*w := by
  have h0 : (181:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤229 := by exact_mod_cast hd1
  have hLo : (146:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(200:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 411 64 146 200 192 421 w (31/25) (441/40) (1027/1000) (831/1000) (527/500) (24423/200) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block4 (t d : Nat) (w : ℝ) (hd0 : 185≤d) (hd1 : d≤187)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-49≤w) (hw3 : w≤(d:ℝ)-42+1) (ht : 31*w≤t) :
    feasible21 t w (1361/1000) ∧ (49:ℝ)≤((1361/1000)-1)*w := by
  have h0 : (185:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤187 := by exact_mod_cast hd1
  have hLo : (136:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(146:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 10 10 421 51 136 146 182 418 w (1361/1000) (5011/500) (128/125) (737/1000) (981/1000) (50343/500) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block5 (t d : Nat) (w : ℝ) (hd0 : 191≤d) (hd1 : d≤227)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-49≤w) (hw3 : w≤(d:ℝ)-42+1) (ht : 31*w≤t) :
    feasible21 t w (673/500) ∧ (49:ℝ)≤((673/500)-1)*w := by
  have h0 : (191:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤227 := by exact_mod_cast hd1
  have hLo : (142:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(186:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 400 65 142 186 193 420 w (673/500) (441/40) (257/250) (171/200) (537/500) (4887/40) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block6 (t d : Nat) (w : ℝ) (hd0 : 229≤d) (hd1 : d≤241)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-49≤w) (hw3 : w≤(d:ℝ)-42+1) (ht : 31*w≤t) :
    feasible21 t w (1273/1000) ∧ (49:ℝ)≤((1273/1000)-1)*w := by
  have h0 : (229:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤241 := by exact_mod_cast hd1
  have hLo : (180:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(200:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 12 12 465 67 180 200 195 431 w (1273/1000) (1503/125) (513/500) (401/500) (1031/1000) (145353/1000) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block7 (t d : Nat) (w : ℝ) (hd0 : 203≤d) (hd1 : d≤203)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-63≤w) (hw3 : w≤(d:ℝ)-54+1) (ht : 31*w≤t) :
    feasible21 t w (29/20) ∧ (63:ℝ)≤((29/20)-1)*w := by
  have h0 : (203:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤203 := by exact_mod_cast hd1
  have hLo : (140:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(150:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 10 10 434 56 140 150 186 419 w (29/20) (10021/1000) (128/125) (179/250) (193/200) (50343/500) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block8 (t d : Nat) (w : ℝ) (hd0 : 205≤d) (hd1 : d≤227)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-63≤w) (hw3 : w≤(d:ℝ)-54+1) (ht : 31*w≤t) :
    feasible21 t w (361/250) ∧ (63:ℝ)≤((361/250)-1)*w := by
  have h0 : (205:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤227 := by exact_mod_cast hd1
  have hLo : (142:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(174:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 400 65 142 174 193 420 w (361/250) (441/40) (257/250) (171/200) (537/500) (4887/40) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block9 (t d : Nat) (w : ℝ) (hd0 : 229≤d) (hd1 : d≤257)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-63≤w) (hw3 : w≤(d:ℝ)-54+1) (ht : 31*w≤t) :
    feasible21 t w (69/50) ∧ (63:ℝ)≤((69/50)-1)*w := by
  have h0 : (229:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤257 := by exact_mod_cast hd1
  have hLo : (166:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(204:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 12 12 428 73 166 204 199 427 w (69/50) (6013/500) (1029/1000) (87/100) (543/500) (29113/200) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block10 (t d : Nat) (w : ℝ) (hd0 : 221≤d) (hd1 : d≤235)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-77≤w) (hw3 : w≤(d:ℝ)-66+1) (ht : 31*w≤t) :
    feasible21 t w (307/200) ∧ (77:ℝ)≤((307/200)-1)*w := by
  have h0 : (221:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤235 := by exact_mod_cast hd1
  have hLo : (144:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(170:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 405 68 144 170 195 420 w (307/200) (441/40) (257/250) (843/1000) (133/125) (4887/40) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block11 (t d : Nat) (w : ℝ) (hd0 : 239≤d) (hd1 : d≤271)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-77≤w) (hw3 : w≤(d:ℝ)-66+1) (ht : 31*w≤t) :
    feasible21 t w (369/250) ∧ (77:ℝ)≤((369/250)-1)*w := by
  have h0 : (239:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤271 := by exact_mod_cast hd1
  have hLo : (162:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(206:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 12 12 418 79 162 206 202 426 w (369/250) (12027/1000) (1029/1000) (891/1000) (1103/1000) (29113/200) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block12 (t d : Nat) (w : ℝ) (hd0 : 239≤d) (hd1 : d≤253)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-91≤w) (hw3 : w≤(d:ℝ)-78+1) (ht : 31*w≤t) :
    feasible21 t w (323/200) ∧ (91:ℝ)≤((323/200)-1)*w := by
  have h0 : (239:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤253 := by exact_mod_cast hd1
  have hLo : (148:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(176:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 417 73 148 176 199 422 w (323/200) (1378/125) (1027/1000) (41/50) (523/500) (24423/200) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block13 (t d : Nat) (w : ℝ) (hd0 : 257≤d) (hd1 : d≤283)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-91≤w) (hw3 : w≤(d:ℝ)-78+1) (ht : 31*w≤t) :
    feasible21 t w (1549/1000) ∧ (91:ℝ)≤((1549/1000)-1)*w := by
  have h0 : (257:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤283 := by exact_mod_cast hd1
  have hLo : (166:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(206:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 12 12 428 83 166 206 205 427 w (1549/1000) (6013/500) (1029/1000) (87/100) (543/500) (29113/200) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block14 (t d : Nat) (w : ℝ) (hd0 : 257≤d) (hd1 : d≤271)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-105≤w) (hw3 : w≤(d:ℝ)-90+1) (ht : 31*w≤t) :
    feasible21 t w (1691/1000) ∧ (105:ℝ)≤((1691/1000)-1)*w := by
  have h0 : (257:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤271 := by exact_mod_cast hd1
  have hLo : (152:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(182:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 428 79 152 182 202 423 w (1691/1000) (1378/125) (513/500) (399/500) (257/250) (15257/125) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block15 (t d : Nat) (w : ℝ) (hd0 : 277≤d) (hd1 : d≤299)
    (hw1 : (36:ℝ)≤w) (hw2 : (d:ℝ)-105≤w) (hw3 : w≤(d:ℝ)-90+1) (ht : 31*w≤t) :
    feasible21 t w (1611/1000) ∧ (105:ℝ)≤((1611/1000)-1)*w := by
  have h0 : (277:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤299 := by exact_mod_cast hd1
  have hLo : (172:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(210:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 12 12 444 87 172 210 207 429 w (1611/1000) (481/40) (257/250) (839/1000) (1061/1000) (29099/200) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block16 (t d : Nat) (w : ℝ) (hd0 : 181≤d) (hd1 : d≤233)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-39≤w) (hw3 : w≤(d:ℝ)-36+1) (ht : 31*w≤t) :
    feasible21 t w (1271/1000) ∧ (39:ℝ)≤((1271/1000)-1)*w := by
  have h0 : (181:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤233 := by exact_mod_cast hd1
  have hLo : (144:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(198:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 405 65 144 198 193 420 w (1271/1000) (441/40) (257/250) (843/1000) (133/125) (4887/40) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block17 (t d : Nat) (w : ℝ) (hd0 : 209≤d) (hd1 : d≤241)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-65≤w) (hw3 : w≤(d:ℝ)-60+1) (ht : 31*w≤t) :
    feasible21 t w (363/250) ∧ (65:ℝ)≤((363/250)-1)*w := by
  have h0 : (209:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤241 := by exact_mod_cast hd1
  have hLo : (144:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(182:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 405 68 144 182 195 420 w (363/250) (441/40) (257/250) (843/1000) (133/125) (4887/40) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block18 (t d : Nat) (w : ℝ) (hd0 : 247≤d) (hd1 : d≤259)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-65≤w) (hw3 : w≤(d:ℝ)-60+1) (ht : 31*w≤t) :
    feasible21 t w (679/500) ∧ (65:ℝ)≤((679/500)-1)*w := by
  have h0 : (247:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤259 := by exact_mod_cast hd1
  have hLo : (182:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(200:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 12 12 470 72 182 200 198 431 w (679/500) (1503/125) (513/500) (793/1000) (128/125) (145353/1000) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block19 (t d : Nat) (w : ℝ) (hd0 : 229≤d) (hd1 : d≤229)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-91≤w) (hw3 : w≤(d:ℝ)-84+1) (ht : 31*w≤t) :
    feasible21 t w (204/125) ∧ (91:ℝ)≤((204/125)-1)*w := by
  have h0 : (229:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤229 := by exact_mod_cast hd1
  have hLo : (144:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(146:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 10 10 446 61 144 146 190 420 w (204/125) (10021/1000) (1023/1000) (87/125) (19/20) (100637/1000) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block20 (t d : Nat) (w : ℝ) (hd0 : 239≤d) (hd1 : d≤257)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-91≤w) (hw3 : w≤(d:ℝ)-84+1) (ht : 31*w≤t) :
    feasible21 t w (323/200) ∧ (91:ℝ)≤((323/200)-1)*w := by
  have h0 : (239:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤257 := by exact_mod_cast hd1
  have hLo : (148:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(174:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 417 73 148 174 199 422 w (323/200) (1378/125) (1027/1000) (41/50) (523/500) (24423/200) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block21 (t d : Nat) (w : ℝ) (hd0 : 263≤d) (hd1 : d≤283)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-91≤w) (hw3 : w≤(d:ℝ)-84+1) (ht : 31*w≤t) :
    feasible21 t w (153/100) ∧ (91:ℝ)≤((153/100)-1)*w := by
  have h0 : (263:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤283 := by exact_mod_cast hd1
  have hLo : (172:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(200:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 12 12 444 81 172 200 203 429 w (153/100) (481/40) (257/250) (839/1000) (1061/1000) (29099/200) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block22 (t d : Nat) (w : ℝ) (hd0 : 269≤d) (hd1 : d≤283)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-117≤w) (hw3 : w≤(d:ℝ)-108+1) (ht : 31*w≤t) :
    feasible21 t w (177/100) ∧ (117:ℝ)≤((177/100)-1)*w := by
  have h0 : (269:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤283 := by exact_mod_cast hd1
  have hLo : (152:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(176:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 428 80 152 176 203 423 w (177/100) (1378/125) (513/500) (399/500) (257/250) (15257/125) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block23 (t d : Nat) (w : ℝ) (hd0 : 287≤d) (hd1 : d≤311)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-117≤w) (hw3 : w≤(d:ℝ)-108+1) (ht : 31*w≤t) :
    feasible21 t w (1689/1000) ∧ (117:ℝ)≤((1689/1000)-1)*w := by
  have h0 : (287:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤311 := by exact_mod_cast hd1
  have hLo : (170:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(204:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 12 12 439 89 170 204 208 428 w (1689/1000) (6013/500) (257/250) (849/1000) (1069/1000) (29099/200) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block24 (t d : Nat) (w : ℝ) (hd0 : 299≤d) (hd1 : d≤305)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-143≤w) (hw3 : w≤(d:ℝ)-132+1) (ht : 31*w≤t) :
    feasible21 t w (1917/1000) ∧ (143:ℝ)≤((1917/1000)-1)*w := by
  have h0 : (299:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤305 := by exact_mod_cast hd1
  have hLo : (156:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(174:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 439 86 156 174 206 424 w (1917/1000) (11023/1000) (513/500) (389/500) (1013/1000) (15257/125) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block25 (t d : Nat) (w : ℝ) (hd0 : 307≤d) (hd1 : d≤337)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-143≤w) (hw3 : w≤(d:ℝ)-132+1) (ht : 31*w≤t) :
    feasible21 t w (234/125) ∧ (143:ℝ)≤((234/125)-1)*w := by
  have h0 : (307:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤337 := by exact_mod_cast hd1
  have hLo : (164:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(206:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 12 12 423 100 164 206 213 426 w (234/125) (12027/1000) (1029/1000) (881/1000) (219/200) (29113/200) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block26 (t d : Nat) (w : ℝ) (hd0 : 329≤d) (hd1 : d≤331)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-169≤w) (hw3 : w≤(d:ℝ)-156+1) (ht : 31*w≤t) :
    feasible21 t w (2057/1000) ∧ (169:ℝ)≤((2057/1000)-1)*w := by
  have h0 : (329:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤331 := by exact_mod_cast hd1
  have hLo : (160:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(176:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 450 93 160 176 210 425 w (2057/1000) (11023/1000) (41/40) (379/500) (997/1000) (30499/250) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block27 (t d : Nat) (w : ℝ) (hd0 : 335≤d) (hd1 : d≤361)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-169≤w) (hw3 : w≤(d:ℝ)-156+1) (ht : 31*w≤t) :
    feasible21 t w (2019/1000) ∧ (169:ℝ)≤((2019/1000)-1)*w := by
  have h0 : (335:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤361 := by exact_mod_cast hd1
  have hLo : (166:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(206:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 12 12 428 107 166 206 216 427 w (2019/1000) (6013/500) (1029/1000) (87/100) (543/500) (29113/200) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block28 (t d : Nat) (w : ℝ) (hd0 : 361≤d) (hd1 : d≤367)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-195≤w) (hw3 : w≤(d:ℝ)-180+1) (ht : 31*w≤t) :
    feasible21 t w (87/40) ∧ (195:ℝ)≤((87/40)-1)*w := by
  have h0 : (361:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤367 := by exact_mod_cast hd1
  have hLo : (166:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(188:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 11 11 467 105 166 188 215 427 w (87/40) (5511/500) (128/125) (731/1000) (122/125) (121937/1000) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

theorem block29 (t d : Nat) (w : ℝ) (hd0 : 371≤d) (hd1 : d≤389)
    (hw1 : (144:ℝ)≤w) (hw2 : (d:ℝ)-195≤w) (hw3 : w≤(d:ℝ)-180+1) (ht : 31*w≤t) :
    feasible21 t w (527/250) ∧ (195:ℝ)≤((527/250)-1)*w := by
  have h0 : (371:ℝ)≤d := by exact_mod_cast hd0
  have h1 : (d:ℝ)≤389 := by exact_mod_cast hd1
  have hLo : (176:ℝ)≤w := by linarith only [hw1,hw2,h0]
  have hHi : w≤(210:ℝ) := by linarith only [hw3,h1]
  refine ⟨rationalPlan69 t 12 12 454 114 176 210 219 430 w (527/250) (481/40) (1027/1000) (41/50) (523/500) (18178/125) ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])

end Stage69
