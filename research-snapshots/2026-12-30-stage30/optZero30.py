"""Exploration only, not a certificate. Improve the low-theta seven-block geometry."""
import sys
sys.path.insert(0,'../libre29')
from coupled15 import *
from scipy.optimize import minimize
W=7;cols=np.arange(4)-1.5
def unpack(x):
 R,a,b,c,d,y,z=x
 return R,np.array([a,b,c,7-2*(a+b+c),c,b,a]),np.array([d,3.5-d,3.5-d,d]),np.array([y,z,-z,-y])
x0=np.r_[11.47878857,.22241319,.92716119,1.49516136,1.59583257,-.18607291,-.07173399]
for mom,res,its in [(24,240,200),(40,400,160)]:
 def score(x):
    R,a,D,Y=unpack(x)
    if min(a)<.03 or min(D)<.03 or R<9 or R>14 or np.max(abs(Y))>.5:return 10000
    return upper(R,a,cols,D,Y,0,mom=mom,res=res)-lowcoupled(R,a,cols,D,Y,res=res)
 rr=minimize(score,x0,method='Nelder-Mead',options={'maxiter':its,'xatol':.000015,'fatol':.00001})
 x0=rr.x
 R,a,D,Y=unpack(rr.x)
 lo=lowcoupled(R,a,cols,D,Y,res=1200)
 print('OPT',mom,res,rr.fun,R,a,D,Y,'lower',lo,'upper',upper(R,a,cols,D,Y,0,mom=64,res=1000),'gap',upper(R,a,cols,D,Y,0,mom=64,res=1000)-lo,flush=True)
