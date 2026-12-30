from coupled15 import *
cols=np.arange(4)-1.5
def unpack(x):
    R,a,b,d,y,z=x;return R,np.array([a,b,5-2*(a+b),b,a]),np.array([d,2.5-d,2.5-d,d]),np.array([y,z,-z,-y])
x0=np.r_[8.607,.69538,1.14677,1.16808,-.11131,-.04474]
for T in [1,.75,.5,.25,0]:
 def score(x):
    R,a,D,Y=unpack(x)
    if min(a)<.03 or min(D)<.03 or R<1 or R>30 or np.max(abs(Y))>2:return 10000
    return upper(R,a,cols,D,Y,T,mom=14,res=120)-lowcoupled(R,a,cols,D,Y,res=160)
 rr=minimize(score,x0,method='Nelder-Mead',options={'maxiter':220,'xatol':.0001,'fatol':.00005})
 R,a,D,Y=unpack(rr.x)
 vals=[upper(R,a,cols,D,Y,T,mom=50,res=500)]
 lo=lowcoupled(R,a,cols,D,Y,res=800)
 print('ADAPT',T,rr.fun,R,a,D,Y,'gap',max(vals)-lo,'lower',lo,'upper',vals,flush=True)
 x0=rr.x
