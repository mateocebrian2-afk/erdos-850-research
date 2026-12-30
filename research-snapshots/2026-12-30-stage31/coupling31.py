"""Exploration: dual coefficients and exact rational integral at the seven-block profile."""
import sys
sys.path.insert(0,'../libre29')
from coupled15 import *
from fractions import Fraction as Q
a=np.array([.23,.93,1.49,1.70,1.49,.93,.23])
D=np.array([1.61,1.89,1.89,1.61]);Y=np.array([-.18,-.07,.07,.18]);c=np.arange(4)-1.5
bonus,param,pmin=coupled3(11.52,a,c,D,Y,res=4000,details=True)
print('bonus weighted',bonus,'pmin centered',pmin)
print('s0',np.r_[param[:6],0])
print('lambda',param[6:].reshape(7,3))
# Work in original y=m/K, K=100*n; original y=centered y+1.015.
# h=k-3; y0=y-1.015. k*y = h*y0 + 3*y0 + 1.015*k.
# row offset s = s0 -1.015*k, then common term 3*y0 is irrelevant to dual gap.
# choose centered order h, use thresholds in units of n for exact arithmetic.
starts=[Q(3,100),Q(0),Q(14,100),Q(39,100)]
ends=[Q(164,100),Q(189,100),Q(203,100),Q(200,100)]
S=[Q(x,100) for x in [23,93,149,170,149,93,23]]
def count(T):return sum(max(Q(0),min(T,b)-a) for a,b in zip(starts,ends))
def quant(q):
 knots=sorted(set(starts+ends))
 for x,y in zip(knots,knots[1:]):
  cx,cy=count(x),count(y)
  if cx<=q<=cy and cy>cx:return x+(q-cx)*(y-x)/(cy-cx)
T=[quant(sum(S[k:])) for k in range(1,7)]
print('thresholds',T, [float(t) for t in T])
# offsets for base min (row k): s_base=-sum_{a=1..k}T_a
base=[-sum(T[:k]) for k in range(7)]
s0=np.r_[param[:6],0]
s=[Q(round(float(s0[k]-1.015*k)*10000),10000) for k in range(7)]
lam=[[Q(round(float(x)*10000),10000) for x in row] for row in param[6:].reshape(7,3)]
print('s exact',s)
print('lam exact',lam)
print('base exact',base)
# U(y)=min_k k*y+s_k+lam_{k,r}; V(y)=min k*y+base[k].
# difference U-V piecewise affine; exact integral and absolute Lipschitz.
def line_min(lines,x):return min(k*x+v for k,v in lines)
def integral_diff(j):
 A=[(k,s[k]+lam[k][j%3]) for k in range(7)]
 B=list(enumerate(base))
 def intersect(lines):
  return [(v2-v1)/Q(k1-k2) for k1,v1 in lines for k2,v2 in lines if k1!=k2]
 pts=sorted({starts[j],ends[j]}|{x for x in intersect(A)+intersect(B) if starts[j]<x<ends[j]})
 I=Q(0)
 for x,y in zip(pts,pts[1:]):
  I+=(y-x)*((line_min(A,x)-line_min(B,x))+(line_min(A,y)-line_min(B,y)))/2
 return I
ints=[integral_diff(j) for j in range(4)]
A=(1+sum(Q(1,3**i) for i in range(1,9)))/2
const=sum(ints)-sum(S[k]*(s[k]-base[k]) for k in range(7))-sum(x*x/(4*A) for row in lam for x in row)
val=const-sum(x*x for x in S)/4
print('integrals',[float(x) for x in ints], 'sum',float(sum(ints)))
print('const (p3 before factorial)',float(const),'val asymptotic',float(val),'gain weighted',float(val)*log2(3))
print('s minus base',float(sum(S[k]*(s[k]-base[k]) for k in range(7))))
print('lam square penalty',float(sum(x*x/(4*A) for row in lam for x in row)))
for j in range(4):
 A1=[(k,s[k]+lam[k][j%3]) for k in range(7)]
 B1=list(enumerate(base))
 pts=[starts[j],ends[j]]+[(v2-v1)/Q(k1-k2) for lines in (A1,B1) for k1,v1 in lines for k2,v2 in lines if k1!=k2 and starts[j]< (v2-v1)/Q(k1-k2)<ends[j]]
 V=[line_min(A1,x)-line_min(B1,x) for x in pts]
 print(j,'min',float(min(V)),'max',float(max(V)))
