"""Refine the finite bounds on the shift. Reuse the exact stage 80 checker."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"stage80"))
from makePlans80 import cert, fmt
plans = [
 (400,450,31,17000000,26,15,122),
 (716,864,31,21900000000,35,20,122),
 (789,864,100,219000000000,38,21,123),
 (856,864,1000,1200000000000,40,21,124),
]
if __name__ == '__main__':
    print("""import Plan80

/- Generated with makePlans81.py. Each certificate is verified in Lean. -/
namespace Stage81
open Stage80
set_option maxHeartbeats 0
set_option exponentiation.threshold 8000
""")
    for plan in plans:
        lo,hi,v,T,W,H,s=plan
        k,mf,mk,L,*rest=cert(*plan)
        print(f"""theorem plan{lo}v{v} (t : ℕ) (w : ℝ) (hw : {lo}≤w) (hw' : w≤{hi}) (htw : {v}*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ {T} ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨{fmt(L)},by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t {W} {H} {k} {lo} {hi} {mf} {mk} {v} w {fmt(L)}
    {' '.join(map(fmt,rest))}
    {'?_ '*5}hw hw' htw {' '.join(['?_']*19)}
  all_goals norm_num
""")
    print("end Stage81")
