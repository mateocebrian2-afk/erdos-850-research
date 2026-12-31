"""Exploratory asymmetric profile; no interval cert."""
from couple36 import *
src=inspect.getsource(coupled9).replace('ix=np.argsort(y);sv=y[ix]','ix=np.argsort(-y);sv=-y[ix]')
exec(src)
def run(W,s,d0):
 cols=np.array([-.5,.5])
 def unpack(x):
    R=x[0]; a=np.r_[x[1:W],W-sum(x[1:W])]
    D=np.array([x[W],W-x[W]])
    Y=np.array([x[W+1],0])
    return R,a,D,Y
 def score(x):
    R,a,D,Y=unpack(x)
    if min(a)<.01 or min(D)<.01 or R<1 or R>30 or np.max(abs(Y))>3:return 10000
    return max(upper(R,a,cols,D,Y,T,mom=10,res=85) for T in (0,.5,1))-binary(R,a,s)-coupled9(a,cols,D,Y,res=100)
 x0=np.r_[W*2,np.ones(W-1),d0,0.]
 rr=minimize(score,x0,method='Nelder-Mead',options={'maxiter':250,'xatol':.0003,'fatol':.0002})
 R,a,D,Y=unpack(rr.x)
 vals=[upper(R,a,cols,D,Y,T,mom=30,res=250) for T in np.linspace(0,1,7)]
 lo=binary(R,a,s)+coupled9(a,cols,D,Y,res=300)
 print(W,s,d0,'gap',max(vals)-lo,'approx',rr.fun,'R,a,D,Y',R,a,D,Y,'lower',lo,'upper',vals,flush=True)
for w in (2,3,4):
 for d in (.1,.5,1.):
    run(w,4,d)
