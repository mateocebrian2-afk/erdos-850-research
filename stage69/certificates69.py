from fractions import Fraction as Q
import csv,math,json
from collections import Counter
from pathlib import Path
src=Path(__file__).parent
charts=[tuple(map(int,(r['b'],r['u'],r['d']))) for r in csv.DictReader(open(src/'../stage68/frontier68.csv')) if r['bennett_coprime']=='1']
def ceil(x):return -(-x.numerator//x.denominator)
def up(x,scale=1000):return Q(ceil(x*scale),scale)
def sqrtup(x,scale=1000):
 y=x*scale*scale
 r=math.isqrt(y.numerator//y.denominator)
 if Q(r*r)<y:r+=1
 return Q(r,scale)
def logm(x):
 n=x**32
 return (n-1).bit_length()
def cert(b,u,d0,d1,W,H):
 lo=max(b*b,d0-u*(b+1));hi=d1-b*u+1
 if hi<lo:return None
 k=31*lo//W
 if k<1:return None
 R=up(Q(W)+Q(W-1,k));D=up(Q(W,H)+Q(W,k));L=up(1+Q(u*(b+1),lo))
 F=ceil(max(Q(H-1)*R*L/Q('2.52'),Q(hi)*D*L/4))
 A=up(Q(H)*R/lo)
 Z=sqrtup(A*A+(Q('.631')*D)**2)
 G=sqrtup(Q(W*(W*W-1)*H)*D)
 mf,mk=logm(F),logm(2*W*k)
 gap=Q(W*W-W,2) - (G/12*(A+Q('.631')*D+Z)+Q(W,2)*((Q(mf)*Q('.694')/32+Q('1.5'))/Q('1.098')+2*Q(mk)*Q('.694')/32/(k*Q('1.098'))))
 if gap<=0 or Q(H,lo)+Q('.631')*D/W>1 or R>Q(4*W,3):return None
 return dict(b=b,u=u,d0=d0,d1=d1,W=W,H=H,k=k,F=F,lo=lo,hi=hi,mf=mf,mk=mk,L=L,R=R,D=D,A=A,Z=Z,G=G,gap=gap)
def best(b,u,d0,d1):
 rows=[x for W in range(5,23) for H in range(W, W+4) if (x:=cert(b,u,d0,d1,W,H))]
 return max(rows,key=lambda x:x['gap'],default=None)
# For each chart find exact rational feasible plan. Compress contiguous runs
# by greedily expanding to the greatest endpoint with one feasible plan.
plans=[]; surviving=[]
for b in (6,12):
 for u in range(3,16,2):
  dd=[d for B,U,d in charts if (B,U)==(b,u)]
  i=0
  while i<len(dd):
   x=best(b,u,dd[i],dd[i])
   if x is None:
    surviving.append((b,u,dd[i]));i+=1;continue
   j=i+1
   while j<len(dd):
    p=best(b,u,dd[i],dd[j])
    if p is None:break
    x=p;j+=1
   plans.append(x);i=j
print('plans',len(plans),'exclude',482-len(surviving),'remain',len(surviving))
for p in plans:print(p['b'],p['u'],p['d0'],p['d1'],p['lo'],p['hi'],p['W'],p['H'],float(p['gap']))
# Emit exact parameters and finite survivor table.
def s(x):return str(x)
(src/'plans69.json').write_text(json.dumps([{k:s(v) for k,v in p.items()} for p in plans],indent=2))
with (src/'survivors69.csv').open('w',newline='') as f:
 w=csv.writer(f);w.writerow(['b','u','d']);w.writerows(surviving)
def lr(v):
 if isinstance(v,int):return str(v)
 return f'({v.numerator}/{v.denominator})'
out=['import Inputs69','import RationalPlan69','namespace Stage69','open Cubic850 Real','set_option maxHeartbeats 0']
for i,p in enumerate(plans):
 b,u,d0,d1=[p[k] for k in ('b','u','d0','d1')]
 W,H,k,F,lo,hi,mf,mk=[p[k] for k in ('W','H','k','F','lo','hi','mf','mk')]
 L,R,D,A,Z,G=[lr(p[k]) for k in ('L','R','D','A','Z','G')]
 # Use bounds returned from inputs69 for generic b,u,d and this interval.
 out+= [f'theorem block{i} (t d : Nat) (w : ℝ) (hd0 : {d0}≤d) (hd1 : d≤{d1})',
 f'    (hw1 : ({b*b}:ℝ)≤w) (hw2 : (d:ℝ)-{u*(b+1)}≤w) (hw3 : w≤(d:ℝ)-{b*u}+1) (ht : 31*w≤t) :',
 f'    feasible21 t w {L} ∧ ({u*(b+1)}:ℝ)≤({L}-1)*w := by',
 f'  have h0 : ({d0}:ℝ)≤d := by exact_mod_cast hd0',
 f'  have h1 : (d:ℝ)≤{d1} := by exact_mod_cast hd1',
 f'  have hLo : ({lo}:ℝ)≤w := by linarith only [hw1,hw2,h0]',
 f'  have hHi : w≤({hi}:ℝ) := by linarith only [hw3,h1]',
 f'  refine ⟨rationalPlan69 t {W} {H} {k} {F} {lo} {hi} {mf} {mk} w {L} {R} {D} {A} {Z} {G} ?_ ?_ ?_ ?_ ?_ hLo hHi ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩',
 '  all_goals first | (norm_num; done) | (decide; done) | (nlinarith only [hLo])',
 '']
out+=['end Stage69']
(src/'Blocks69.lean').write_text('\n'.join(out)+'\n')
