"""Generate exact rational plans. Reuse the stage 77 arithmetic checker."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'stage77'))
from makePlans77 import cert, fmt, Q

plans = [(1128,1164,3,42,26),(1164,1188,5,43,27),(1188,1212,7,45,28),
         (1212,1224,9,43,27),(1224,1236,11,43,28),(1236,1248,13,44,28),
         (1248,1300,15,44,28),(1300,1600,15,42,27)]
print("""import Plan76

/- Generated with makeCaps78.py. Each certificate is verified in Lean. -/
namespace Stage78
open Stage76
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500
""")
for lo,hi,u,W,H in plans:
    L=1+Q(u*396680000000,lo)
    k,mf,mk,*params=cert(lo,hi,L,W,H)
    print(f"""theorem cap{lo} (t : ℕ) (w : ℝ) (hw : {lo}≤w) (hw' : w≤{hi}) (htw : 31*w≤t) :
    feasible76 t w {fmt(L)} := by
  refine rationalPlan76 t {W} {H} {k} {lo} {hi} {mf} {mk} w {fmt(L)}
    {' '.join(map(fmt,params))}
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num
""")
print("""def cutoff78 (u : ℕ) : ℕ :=
  if u≤3 then 1128 else if u≤5 then 1164 else if u≤7 then 1188 else
  if u≤9 then 1212 else if u≤11 then 1224 else if u≤13 then 1236 else 1248

theorem capPlans78 (t u : ℕ) (w : ℝ) (hu : u≤15)
    (hw : (cutoff78 u:ℝ)≤w) (hw' : w≤1600) (htw : 31*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 396680000000*(u:ℝ) ≤ (L-1)*w ∧ feasible76 t w L := by
  have hw0 : 1128 ≤ w := by
    refine le_trans ?_ hw
    exact_mod_cast (show 1128 ≤ cutoff78 u by unfold cutoff78; split_ifs <;> omega)
  have h1128 := hw0""")
for lo,hi,u,W,H in plans:
    L=1+Q(u*396680000000,lo)
    print(f"""  rcases le_or_gt {hi} w with h{hi}|h{hi}
  case inr =>
    have hu' : u≤{u} := by""")
    if u==15: print("      exact hu")
    else: print(f"""      have hc : cutoff78 u < {hi} := by exact_mod_cast hw.trans_lt h{hi}
      unfold cutoff78 at hc
      split_ifs at hc <;> omega""")
    print(f"""    refine ⟨{fmt(L)},by norm_num,?_,cap{lo} t w h{lo} h{hi}.le htw⟩
    linarith only [h{lo},show (u:ℝ)≤{u} by exact_mod_cast hu']""")
print(f"""  refine ⟨{fmt(L)},by norm_num,?_,cap1300 t w h1300 hw' htw⟩
  linarith only [h1300,show (u:ℝ)≤15 by exact_mod_cast hu]

end Stage78
#print axioms Stage78.capPlans78""")
