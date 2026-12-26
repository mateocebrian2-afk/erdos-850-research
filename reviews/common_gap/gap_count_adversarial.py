"""Adversarial search (Claude review of GAP_COUNT): try to build a configuration satisfying the note's
constraints in which no selection works, by adding cuts that defeat each best selection found.
A configuration without a working selection would contradict the note's argument."""
import sys, numpy as np
from math import gcd
from scipy.optimize import linprog
E=float(sys.argv[1]);rng=np.random.default_rng(int(sys.argv[2]));structs=int(sys.argv[3])
eps=1e-9;tol=1e-7
def bestsel(w,ex,cap):
    n=len(w);h=n//2
    def half(ws,es):
        k=len(ws);m=np.arange(1<<k);b=((m[:,None]>>np.arange(k))&1)
        return b,b@ws,b@es
    lb,lw,le=half(w[:h],ex[:h]);rb,rw,re=half(w[h:],ex[h:])
    o=np.argsort(rw);rw2=rw[o];cm=np.maximum.accumulate(re[o]);arg=np.zeros(len(o),int)
    bi=0
    for k in range(len(o)):
        if re[o[k]]>=re[o[bi]]:bi=k
        arg[k]=o[bi]
    j=np.searchsorted(rw2,cap-lw+1e-12,side="right")-1
    ok=np.nonzero(j>=0)[0];val=le[ok]+cm[j[ok]];t=np.argmax(val)
    li=ok[t];ri=arg[j[li]]
    return val[t],np.concatenate([lb[li],rb[ri]])
tried=found=0;iters_total=0;closest=9
for st in range(structs):
    occ=[]
    for i in range(3):
        for _ in range(rng.integers(6,11)):
            u=rng.random()
            if u<0.55: r,s=int(rng.choice([2,2,3,3,4,4,4,5,6,8])),1
            elif u<0.75: r,s=1,int(rng.integers(2,6))
            elif u<0.9: r,s=int(rng.integers(2,7)),int(rng.integers(2,7))
            else: r,s=1,1
            occ.append((i,r,s))
    n=len(occ);nv=n+1;Aeq=[];beq=[];Aub=[];bub=[]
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
    R=np.array([o[1]-1 for o in occ],float);S=np.array([o[2]-1 for o in occ],float)
    res=linprog(rng.normal(size=nv),A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*n+[(0,1)],method="highs")
    if res.status!=0:continue
    tried+=1
    for it in range(80):
        res=linprog(rng.normal(size=nv),A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*n+[(0,1)],method="highs")
        if res.status!=0:break
        iters_total+=1
        w=np.maximum(res.x[:n],0);v=res.x[n]
        zr,sr=bestsel(w,R*w,E);zs,ss=bestsel(w,S*w,E)
        mr=zr-(1-E);ms=zs-(v-E);closest=min(closest,max(mr,ms))
        if mr< -tol and ms< -tol:
            found+=1;print("NO SELECTION:",occ,np.round(w,6).tolist(),round(v,6),mr,ms);break
        side,sel=(("r",sr) if mr>=ms else ("s",ss))
        wsel=sel@w
        if rng.random()<0.5 or wsel<E-0.05:       # defeat by excess
            if side=="r":Aub.append(list(sel*R)+[0]);bub.append(1-E-1e-6)
            else:Aub.append(list(sel*S)+[-1]);bub.append(-E-1e-6)
        else:                                      # defeat by weight
            Aub.append(list(-sel.astype(float))+[0]);bub.append(-E-1e-6)
print("E=%g structures tried=%d LP iterations=%d configurations without selection=%d smallest best margin=%.4f"%(E,tried,iters_total,found,closest))
