"""Generate finite Padé interval proofs, with all checks repeated in Lean.
Run with argument six, medium, or upper. This script uses no floating point.
All exponents in the fractional branch are scaled by one hundred.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'stage75'))
from makePanels75 import witness
from math import gcd
def cap(S):
 for w,L in [(84,3),(96,4),(108,7),(120,10),(144,21),(168,34),(264,265)]:
  if S<=(L-1)*w:return S+w
def cover(b,u,e):
 f=b+e
 lo=(125*u+147)*b//75+1
 hi=cap(f*u)-1
 pts=set(d for d in range(lo,hi+1) if gcd(6,d)==1)
 options=[]
 for light in [True,False]:
  z=f*u-(1 if light else e)
  cost=1 if light else 3
  for j in range(hi//f+1):
   for k in range((u-1)//2+int(light),hi//f+1):
    n=b*(j+k+1)
    if f*j+cost>n:continue
    L=max(f*j+cost,2*(f*k+cost)-z)
    R=min(5000 if light else hi,2*n+z-2*(f*k+cost))
    if L>hi or R<lo or L>R:continue
    options.append((min(R,hi),-int(light),-(j+k),L,j,k))
 picks=[]
 bad=[]
 while pts:
  pos=min(pts)
  for R,a,_,L,j,k in sorted(options, reverse=True):
   if L<=pos<=R and witness(u,j,k,bool(a)):
    picks.append((j,k,bool(a),L,R))
    pts.difference_update(range(L,R+1))
    break
  else:bad.append(pos);pts.remove(pos)
 return bad,picks
from fractions import Fraction as F
def fractional(u,s,cap0=84):
 f=6+s
 lo=(125*u+147)*6//75+1
 hi=cap0+11*u-1
 assert hi<=300
 pts=set(d for d in range(lo,hi+1) if gcd(6,d)==1)
 options=[]
 for j in range(hi//f+1):
  for k in range((u+1)//2,hi//f+1):
   n=6*(j+k+1)
   if f*j+F(1,2)>n:continue
   L=max(f*j+F(1,2),f*(2*k-u)+F(3,2))
   R=2*n-f*(2*k-u)-F(3,2)
   if L>hi or R<lo or L>R:continue
   options.append((min(R,hi),-(j+k),L,j,k))
 picks=[];bad=[]
 while pts:
  pos=min(pts)
  for R,_,L,j,k in sorted(options, reverse=True):
   if L<=pos<=R and (w:=witness(u,j,k,True)):
    v,A,B=w
    if 2*max(sum(map(abs,A)),sum(map(abs,B)))>31000000*2**v:continue
    picks.append((j,k,L,R))
    pts.difference_update(range(-(-L//1),R//1+1))
    break
  else:bad.append(pos);pts.remove(pos)
 return bad,picks

def make_case(b,u,e,frac=False):
 if frac:
  bad,pars=fractional(u,F(e,100))
  ps=[(j,k,True,-(-L//1),R//1) for j,k,L,R in pars]
 else:
  bad,ps=cover(b,u,e)
 assert not bad,(b,u,e,bad)
 f=11 if frac else b+e
 height=f'(2^a)^100≤p^{e}' if frac else f'2^a≤p^{e}'
 print(f"""
theorem case{b}u{u} {{p q a c d t r : ℕ}}
    (h : (p,q,a,{b},c,d,t,{u},r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : {height}) : False := by
  have hl := exponent76 h hpmin hca (by decide)
  have _hd := (inputs75 h hca (by decide)).2.2.2.1""")
 if frac:
  print(f'''  have hh5 : 2^a≤p^5 := by
    by_contra! hgt
    have H := Nat.pow_lt_pow_left hgt (by decide : (100:ℕ)≠0)
    rw [←pow_mul] at H
    exact H.not_ge (hh.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have ht := cap77 h hpmin hca hh5 (by decide)''')
 else:
  print('  have ht := cap77 h hpmin hca hh (by decide)')
 print(f'  change d<{cap(f*u)} at ht')
 for i,(j,k,light,L,R) in enumerate(ps):
  v,A,B=witness(u,j,k,light)
  name='frac77' if frac else 'light77' if light else 'weighted75'
  print(f'  have cut{i} : d<{L} ∨ {R}<d := by')
  print('    by_contra! hblock')
  print(f'    apply {name} (j:={j}) (k:={k}) (v:={v}) h hpmin hca (by decide) hh')
  print('      '+str(A))
  print('      '+str(B))
  print('      (by decide +kernel) <;> omega')
 print('  omega')

def height(b,u):
 if b==6:return [405,437,460,476,421,500,500][(u-3)//2]
 if b==12:return 9 if u==3 else 10
 if b==18:return 15 if u==5 else 16
 return b-1

def main(group):
 print('import Cap77')
 if group=='six':print('import Fraction77')
 print('namespace Stage77\nopen Cubic850 Stage75 Stage76\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192\nset_option exponentiation.threshold 8000')
 for b in {'six':[6],'medium':[12,18,24,30,36],'upper':[42,48,54,60,66]}[group]:
  for u in range(3,16,2):
   e=height(b,u)
   if b==6 and e==500:e=5
   make_case(b,u,e,b==6 and e>5)
 print('\nend Stage77')

if __name__=='__main__':main(sys.argv[1])
