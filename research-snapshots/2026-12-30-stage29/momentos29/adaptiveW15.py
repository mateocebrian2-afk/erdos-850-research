from coupled15 import *
import sys
W=int(sys.argv[1]);H=4;cols=np.arange(H)-1.5
def unpack(x):
    R=x[0];na=(W-1)//2;a=x[1:1+na];a=np.r_[a,(W-2*sum(a)),a[::-1]] if W%2 else np.r_[a,W/2-sum(a),W/2-sum(a),a[::-1]]
    d=x[1+na];y,z=x[2+na:];return R,a,np.array([d,W/2-d,W/2-d,d]),np.array([y,z,-z,-y])
if W==6: x0=np.r_[9.73748,.5325,1.1024,1.36,-.1595,-.03076]
elif W==7: x0=np.r_[W*1.6,.48,1.0,1.35,W/4,-.17,-.05]
elif W==8: x0=np.r_[12.5,.20,.75,1.35,1.84,-.19,-.07]
elif W==9: x0=np.r_[13.5,.13,.6,1.25,1.65,2.1,-.22,-.07]
else: raise ValueError(W)
for T in [0,.5,1] if W>=8 else [1,.75,.5,0]:
 def score(x):
    R,a,D,Y=unpack(x)
    if min(a)<.03 or min(D)<.03 or R<1 or R>30 or np.max(abs(Y))>2:return 10000
    return upper(R,a,cols,D,Y,T,mom=14,res=120)-lowcoupled(R,a,cols,D,Y,res=160)
 rr=minimize(score,x0,method='Nelder-Mead',options={'maxiter':240,'xatol':.0001,'fatol':.00005})
 R,a,D,Y=unpack(rr.x)
 vals=[upper(R,a,cols,D,Y,T,mom=48,res=500)]
 lo=lowcoupled(R,a,cols,D,Y,res=800)
 print('ADAPT',W,T,rr.fun,R,a,D,Y,'gap',max(vals)-lo,'lower',lo,'upper',vals,flush=True)
 x0=rr.x
