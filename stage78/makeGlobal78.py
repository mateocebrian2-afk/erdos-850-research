"""Generate two rational plans and the exact list for the product bound."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"stage77"))
from makePlans77 import Q, fmt, cert
if "--csv" in sys.argv:
    print("b,u")
    for u in range(3,280,2):
        for k in range(1,279//u+1):
            print(f"{6*k},{u}")
    sys.exit()

print("""import Plan76
namespace Stage78
open Stage76
set_option maxHeartbeats 0
set_option exponentiation.threshold 6200
""")
for lo,hi,W,H in [(1502,1520,50,31),(1520,1860,51,32)]:
    L=1+Q(147000000000000,lo)
    k,mf,mk,*params=cert(lo,hi,L,W,H)
    print(f"""theorem global{lo} (t : ℕ) (w : ℝ) (hw : {lo}≤w) (hw' : w≤{hi}) (htw : 31*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ 147000000000000 ≤ (L-1)*w ∧ feasible76 t w L := by
  refine ⟨{fmt(L)},by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan76 t {W} {H} {k} {lo} {hi} {mf} {mk} w {fmt(L)}
    {' '.join(map(fmt,params))}
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num
""")
print("""end Stage78
#print axioms Stage78.global1502
#print axioms Stage78.global1520""")
