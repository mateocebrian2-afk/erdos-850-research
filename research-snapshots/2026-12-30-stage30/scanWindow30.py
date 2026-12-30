"""Numerical exploration of clipped Newton weights; not used by Lean."""
import sys
sys.path.insert(0,'../libre29')
from coupled15 import *
from scipy.optimize import minimize_scalar

def binary_window(R,a,lo,hi):
    N=sum(a);sq=sum(a*a)
    def cap(H):
        ends=[0,4*lo,4*hi,100]; pars=[(2.5,0),(2.75,-lo),(2.5,hi-lo)]
        v=0
        for x,y,(s,b) in zip(ends,ends[1:],pars):
            z=max(x,min(y,(H-b)/s))
            v+=(H-b)*(z-x)-s*(z*z-x*x)/2
        return v
    rs=sum((np.maximum(a-lo,0)**2-np.maximum(a-hi,0)**2)/2)
    def obj(h):return N*h-cap(h)-cap(h-R)-1.5*sq-rs
    rr=minimize_scalar(lambda h:-obj(h),bounds=(0,2*R),method='bounded')
    return -rr.fun
def binary_base(R,a):
    W=sum(a);h=(2.5*W+R)/2
    return W*h-h*h/5-(h-R)**2/5-1.5*sum(a*a)

R=11.52
a=np.array([.23,.93,1.49,1.70,1.49,.93,.23])
D=np.array([1.61,1.89,1.89,1.61]);Y=np.array([-.18,-.07,.07,.18]);c=np.arange(4)-1.5
delta=binary_window(R,a,.79,1.07)-binary_base(R,a)
lo=lowcoupled(R,a,c,D,Y,res=1200)
print('FIXED',R,a,D,Y,'base',binary_base(R,a),'window',binary_window(R,a,.79,1.07),'delta',delta,'old coupled',lo,'new coupled',lo+delta,flush=True)
for T in np.linspace(0,1,9):
    up=upper(R,a,c,D,Y,T,mom=48,res=600)
    print('THETA',T,'upper',up,'gap before',up-lo,'gap after',up-lo-delta,flush=True)
# Optimized low-theta profile (not the same as the verified rational geometry).
R=11.530211792684813
a=np.array([.21664794,.92988082,1.49498111,0,1.49498111,.92988082,.21664794]);a[3]=7-sum(a)
D=np.array([1.58767357,1.91232643,1.91232643,1.58767357])
Y=np.array([-.1841502,-.07307446,.07307446,.1841502])
delta=binary_window(R,a,.79,1.07)-binary_base(R,a)
lo=lowcoupled(R,a,c,D,Y,res=1200);up=upper(R,a,c,D,Y,0,mom=64,res=1000)
print('OPTIMIZED ZERO','old gap',up-lo,'delta',delta,'new gap',up-lo-delta,flush=True)
