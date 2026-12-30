"""Exploration only. Optimize the seven-block profile with the clipped dual."""
import sys
sys.path.insert(0,'../libre29')
from coupled15 import *
from scipy.optimize import minimize
W=7;cols=np.arange(4)-1.5
# The active pieces are: first Newton layer beyond 4*hi, second before 4*lo.
# The continuous improvement at its dual optimum is known in closed form.
def bonus(R,a,lo=.79,hi=1.07):
    d=hi-lo
    h=(2.5*W+R+d)/2
    if not (h-d>=10*hi and h-R<=10*lo):return -1
    cap=(h-d)**2/5+(h-R)**2/5+2*d*(lo+hi)
    rs=sum((np.maximum(a-lo,0)**2-np.maximum(a-hi,0)**2)/2)
    baseh=(2.5*W+R)/2
    return W*h-cap-rs-(W*baseh-baseh**2/5-(baseh-R)**2/5)
def unpack(x):
 R,a,b,c,d,y,z=x
 return R,np.array([a,b,c,7-2*(a+b+c),c,b,a]),np.array([d,3.5-d,3.5-d,d]),np.array([y,z,-z,-y])
x0=np.r_[11.52,.23,.93,1.49,1.61,-.18,-.07]
for mom,res,its in [(20,180,180),(32,300,120)]:
 def score(x):
    R,a,D,Y=unpack(x)
    if min(a)<.03 or min(D)<.03 or R<9 or R>14 or np.max(abs(Y))>.5:return 10000
    return upper(R,a,cols,D,Y,0,mom=mom,res=res)-lowcoupled(R,a,cols,D,Y,res=res)-bonus(R,a)
 rr=minimize(score,x0,method='Nelder-Mead',options={'maxiter':its,'xatol':.000015,'fatol':.00001})
 x0=rr.x
 R,a,D,Y=unpack(rr.x)
 lo=lowcoupled(R,a,cols,D,Y,res=1200)+bonus(R,a)
 up=upper(R,a,cols,D,Y,0,mom=64,res=1000)
 print('OPT',mom,res,rr.fun,R,a,D,Y,'lower',lo,'upper',up,'gap',up-lo,'bonus',bonus(R,a),flush=True)
