import sys
sys.path.insert(0,"../libre29")
from coupled15 import *
from fractions import Fraction as Q
a=np.array([.24,.93,1.47,1.72,1.47,.93,.24]);D=np.array([1.58,1.92,1.92,1.58]);Y=np.array([-.19,-.07,.07,.19]);cols=np.arange(4)-1.5
s0,l0,pmin=None,None,None
bonus,par,pmin=coupled3(11.69,a,cols,D,Y,res=4000,details=True)
# shift: raw y = centered y +1.03
s0=np.r_[par[:6],0]; s=[Q(round(float(s0[k]-1.03*k)*100000),100000) for k in range(7)]
lam=[[Q(round(float(x)*100000),100000) for x in row] for row in par[6:].reshape(7,3)]
print('s',s)
print('lam',lam)
S=[Q(round(x*100),100) for x in a]
c=[Q(x,100) for x in [84,96,110,122]]
Dfull=[Q(x,100000) for x in [158018,192018,192018,158018]]
C0=max(lam[0])
print('c0',C0)
def fq(i,z):return max([Q(0)]+[C0-k*(c[i]+z)-s[k]-lam[k][i%3] for k in range(7)])
for M in [128,256,512,1024]:
 traps=[Dfull[i]/M*sum((fq(i,-Dfull[i]/2+j*Dfull[i]/M)+fq(i,-Dfull[i]/2+(j+1)*Dfull[i]/M))/2 for j in range(M)) for i in range(4)]
 off=sum(x*y for x,y in zip(S,s)); g=1+sum(Q(1,3**i) for i in range(1,9));pen=sum(x*x/(2*g) for row in lam for x in row)
 ccoef=7*C0-sum(traps)-off-pen-(g+16)*7/(2*33400)-sum(x*x for x in S)/4+7/(4*33400)-Q(1,33400**2)
 print('M',M,'trap',float(sum(traps)),'U',float(7*C0-sum(traps)),'offset',float(off),'penalty',float(pen),'coef',float(ccoef), 'sum square',float(sum(x*x for x in S)))
N=700; h=1645; L=172; A=79;B=107; sq=sum(round(x*100)**2 for x in a)
clip=sum((max(round(x*100)-A,0)**2-max(round(x*100)-B,0)**2)/2 for x in a)
print('sq',sq,'clip',clip)
bi=(N*h-(h-L-(B-A))**2/5-(h-1169-L)**2/5-2*(B-A)*(A+B)-N*L-1.5*sq-clip)/10000
print('bi',bi,'safe',bi-(2*N+2*(B-A)-1.5*N)/334/10000)
g5=1+sum(Q(1,5**i) for i in range(1,6))
v5=(g5*(Q(sq,4)+4*Q('16.98')**2/7)-Q(sq,4))/2/10000-(g5+10)*700/(2*334*10000)+700/(8*334*10000)-Q(1,33400**2)
print('v5',float(v5))
# ideal b
starts=[Q(x,100) for x in [5,0,14,43]];ends=[a+b for a,b in zip(starts,[Q(158,100),Q(192,100),Q(192,100),Q(158,100)])]
def count(T):return sum(max(Q(0),min(T,b)-a) for a,b in zip(starts,ends))
def quant(q):
 knots=sorted(set(starts+ends))
 for x,y in zip(knots,knots[1:]):
  cx,cy=count(x),count(y)
  if cx<=q<=cy and cy>cx:return x+(q-cx)*(y-x)/(cy-cx)
T=[quant(sum(S[k:])) for k in range(1,7)];base=[-sum(T[:k]) for k in range(7)]
f=lambda x:min(k*x+v for k,v in enumerate(base))
I=Q(0)
for x,y in zip(starts,ends):
 pts=sorted({x,y}|{z for z in T if x<z<y})
 I+=sum((b-a)*(f(a)+f(b))/2 for a,b in zip(pts,pts[1:]))
P=I-sum(S[k]*base[k] for k in range(7))
print('threshold',T,'P',float(P),'C norm approx',float(ccoef-P),'total norm',float(bi)+float(ccoef-P)*log2(3)+float(v5)*log2(5))
