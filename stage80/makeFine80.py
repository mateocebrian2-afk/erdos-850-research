"""Refine the finite bounds on the shift. Reuse the exact stage 80 checker."""
import sys
sys.dont_write_bytecode = True
from makePlans80 import cert, fmt
plans = [
 (940,1000,31,7*73000000000,40,22,123),
 (940,1000,1000,7*460000000000,42,22,124),
 (1040,1128,31,61*73000000000,42,23,124),
 (1040,1128,1000,61*460000000000,45,24,123),
 (1080,1128,31,211*73000000000,43,24,123),
 (1080,1128,1000,123*460000000000,46,24,123),
 (1110,1128,31,211*73000000000,44,24,123),
 (1110,1128,1000,211*460000000000,46,24,124),
]
if __name__ == '__main__':
    print("""import Plan80

/- Generated with makeFine80.py. Each certificate is verified in Lean. -/
namespace Stage80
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
    print("end Stage80")
