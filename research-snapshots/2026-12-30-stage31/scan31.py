"""Numerical diagnostic only. No theorem relies on this optimizer.
Compare the numerical unnormalized analytic ceiling to the new finite floor.
The transport term is added back using its exact continuous-limit value;
finite upper estimates are NOT included."""
import sys
sys.path.insert(0,"../libre29")
from shape15 import *
from fractions import Fraction as Q
a=np.array([.23,.93,1.49,1.70,1.49,.93,.23])
D=np.array([1.61,1.89,1.89,1.61])
Y=np.array([-.18,-.07,.07,.18])
cols=np.arange(4)-1.5
starts=list(map(Q,[".03","0",".14",".39"]))
ends=list(map(Q,["1.64","1.89","2.03","2"]))
T=list(map(Q,["1.9","1.6","1.2275",".8025",".43",".13"]))
S=list(map(Q,[".23",".93","1.49","1.7","1.49",".93",".23"]))
s=[-sum(T[:k]) for k in range(7)]
# Ideal lower transport: independently integrate the active affine pieces.
P=Q(0)
f=lambda y:min(k*y+s[k] for k in range(7))
for x,y in zip(starts,ends):
    nodes=sorted({x,y}|{z for z in T if x<z<y})
    P+=sum((b-a)*(f(a)+f(b))/2 for a,b in zip(nodes,nodes[1:]))
P-=sum(x*y for x,y in zip(S,s))
print("exact ideal vertical transport P/K²:",P,float(P),flush=True)
for R in [11.52,11.554]:
    lower=70.4395+1.245*(R-11.52)
    print("R",R,"proved floor in unnormalized units",lower,flush=True)
    for theta in [0,.125,.25,.5,.75,1]:
        u=upper(R,a,cols,D,Y,theta,mom=48,res=600)
        new_u=u+float(P)*log2(3)
        print(f"theta={theta:.3f} normalized exploration={u:.8f} unnormalized exploration={new_u:.8f} gap={new_u-lower:+.8f}",flush=True)
