"""Stress test of GAP_COUNT sections 2-4 (Claude review).
Random extreme weight configurations (vertices of the constraint polytope, random objective) that
satisfy every constraint the note uses: heights sum(r w)=1 and sum(s w)=v at each position, G<=1,
1-G+L>E, R_i>E, and slope mass <= R_i-E at each position. The note's argument says each admits a
selection of weight <= E whose excess reaches 1-E (larger member, r) or v-E (smaller member, s).
The best selection is found exactly by meet-in-the-middle knapsack."""
import sys, numpy as np
from math import gcd
from scipy.optimize import linprog
E=float(sys.argv[1]);rng=np.random.default_rng(int(sys.argv[2]));trials=int(sys.argv[3])
eps=1e-9;tol=1e-7
def best(w,ex,cap):
    n=len(w);h=n//2
    def half(ws,es):
        k=len(ws);m=np.arange(1<<k);b=((m[:,None]>>np.arange(k))&1).astype(float)
        return b@ws,b@es
    lw,le=half(w[:h],ex[:h]);rw,re=half(w[h:],ex[h:])
    o=np.argsort(rw);rw,re=rw[o],np.maximum.accumulate(re[o])
    j=np.searchsorted(rw,cap-lw+1e-12,side="right")-1
    ok=j>=0
    return np.max(le[ok]+re[j[ok]])
feas=0;fails=[];margins=[]
for tr in range(trials):
    occ=[]
    for i in range(3):
        for _ in range(rng.integers(6,9)):
            u=rng.random()
            if u<0.55: r,s=int(rng.integers(2,10)),1
            elif u<0.75: r,s=1,int(rng.integers(2,6))
            elif u<0.9: r,s=int(rng.integers(2,7)),int(rng.integers(2,7))
            else: r,s=1,1
            occ.append((i,r,s))
    n=len(occ);nv=n+1
    Aeq=[];beq=[];Aub=[];bub=[]
    for i in range(3):
        Aeq.append([o[1]*(o[0]==i) for o in occ]+[0]);beq.append(1)
        Aeq.append([o[2]*(o[0]==i) for o in occ]+[-1]);beq.append(0)
    Aub.append([min(o[1],o[2]) for o in occ]+[0]);bub.append(1)
    Aub.append([min(o[1],o[2])-(o[2]>o[1]) for o in occ]+[0]);bub.append(1-E-eps)
    for i in range(3):
        Aub.append([-(o[0]==i) for o in occ]+[0]);bub.append(-(E+eps))
        sl={}
        for idx,o in enumerate(occ):
            if o[0]==i:g=gcd(o[1],o[2]);sl.setdefault((o[1]//g,o[2]//g),[]).append(idx)
        for cls in sl.values():
            row=[-(o[0]==i) for o in occ]+[0]
            for idx in cls:row[idx]+=1
            Aub.append(row);bub.append(-E)
    kind=tr%3
    if kind==0: obj=rng.normal(size=nv)
    elif kind==1: obj=np.array([(1.0 if o[1]>=5 else -1.0 if o[1] in (2,3,4) else 0.0)+(1.0 if o[2]>=4 else -0.5 if o[2] in (2,3) else 0.0) for o in occ]+[0.0])+0.3*rng.normal(size=nv)
    else: obj=np.array([-(o[1]==1)-(o[2]==1)+0.5*(o[1]>=4) for o in occ]+[1.0])+0.3*rng.normal(size=nv)
    res=linprog(obj,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*n+[(0,1)],method="highs")
    if res.status!=0:continue
    feas+=1;w=np.maximum(res.x[:n],0);v=res.x[n]
    zr=best(w,np.array([o[1]-1 for o in occ])*w,E);zs=best(w,np.array([o[2]-1 for o in occ])*w,E)
    m=max(zr-(1-E),zs-(v-E));margins.append(m)
    if m< -tol:fails.append((occ,np.round(w,5).tolist(),round(v,5),round(m,6)))
print("E=%g trials=%d feasible=%d failures=%d min margin=%s"%(E,trials,feas,len(fails),min(margins) if margins else None))
for f in fails[:3]:print(f)
