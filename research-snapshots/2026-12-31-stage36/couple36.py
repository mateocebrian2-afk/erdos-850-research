"""Exploratory continuous two-level valuation for u=9 (not a proof)."""
import sys, inspect
# shape_support36.py is copied from the earlier stage for reproduction.
from shape_support36 import *
exec(inspect.getsource(upper).replace('W=len(aa);u=15','W=len(aa);u=9'))
def coupled9(aa,cols,hgt,Y,res=100):
    W=len(aa);p=3; H=len(cols)
    y=np.concatenate([((np.arange(res)+.5)/res-.5)*D+s for D,s in zip(hgt,Y)])
    weights=np.repeat(np.array(hgt)/res,res)
    r=np.repeat([round(c-min(cols))%3 for c in cols],res)
    v=np.repeat([round(c-min(cols))%9 for c in cols],res)
    h=np.arange(W)-(W-1)/2
    ix=np.argsort(y);sv=y[ix];wv=weights[ix];f=np.r_[0,np.cumsum(sv*wv)]
    tr=h@np.diff(np.interp(np.r_[0,np.cumsum(aa)],np.r_[0,np.cumsum(wv)],f))
    basic=h[:,None]*y
    def obj(param):
        s=np.r_[param[:W-1],0.]
        lam=param[W-1:W-1+W*3].reshape(W,3)
        mu=param[W-1+W*3:].reshape(W,9)
        points=basic+s[:,None]+lam[:,r]+mu[:,v]
        active=points.argmin(axis=0)
        vals=points[active,np.arange(len(y))]@weights-aa@s-(lam*lam/2).sum()-(mu*mu/3).sum()
        gs=np.bincount(active,weights=weights,minlength=W)-aa
        gl=np.bincount(active*3+r,weights=weights,minlength=W*3).reshape(W,3)-lam
        gm=np.bincount(active*9+v,weights=weights,minlength=W*9).reshape(W,9)-mu/1.5
        return -vals,-np.r_[gs[:-1],gl.ravel(),gm.ravel()]
    rs=minimize(obj,np.zeros(W-1+W*12),jac=True,method='L-BFGS-B',options={'ftol':1e-10,'gtol':1e-5,'maxiter':350,'maxls':40})
    return (-rs.fun+tr-sum(aa**2)/4)*log2(3)
def binary(R,aa,s=4):
    W=len(aa);L=max(aa);ga=3-2.**(3-s);h=min(2*R,(ga*W+R)/2+L)
    return W*h-max(h-L,0)**2/(2*ga)-max(h-R-L,0)**2/(2*ga)-W*L-(s-1)*sum(aa**2)/2
def run(W,H,s=4,stride=1):
 cols=(np.arange(H)-(H-1)/2)*stride
 def unpack(x):
    R=x[0];na=(W-1)//2;nh=(H-1)//2
    t=x[1:1+na];a=np.r_[t,(W-2*sum(t)) if W%2 else W/2-sum(t),t[::-1]] if W%2 else np.r_[t,W/2-sum(t),W/2-sum(t),t[::-1]]
    v=x[1+na:1+na+nh];heights=np.r_[v,W-2*sum(v),v[::-1]] if H%2 else np.r_[v,W/2-sum(v),W/2-sum(v),v[::-1]]
    z=x[1+na+nh:];shifts=np.r_[z,0,-z[::-1]] if H%2 else np.r_[z,-z[::-1]]
    return R,a,heights,shifts
 def score(x):
    R,a,D,Y=unpack(x)
    if min(a)<.03 or min(D)<.03 or R<1 or R>30 or np.max(abs(Y))>2:return 10000
    return max(upper(R,a,cols,D,Y,T,mom=8,res=60) for T in (0,.5,1))-binary(R,a,s)-coupled9(a,cols,D,Y,res=75)
 x0=np.r_[W*1.7,np.ones((W-1)//2)*.8,np.ones((H-1)//2)*W/H,cols[:H//2]*.08]
 r=minimize(score,x0,method='Nelder-Mead',options={'maxiter':170,'xatol':.0005,'fatol':.0002})
 R,a,D,Y=unpack(r.x)
 vals=[upper(R,a,cols,D,Y,T,mom=25,res=200) for T in np.linspace(0,1,7)]
 lo=binary(R,a,s)+coupled9(a,cols,D,Y,res=250)
 print('SHAPE',W,H,s,stride,'gap',max(vals)-lo,'approx',r.fun,'R,a,D,Y',R,a,D,Y,'lower',lo,'upper',vals,flush=True)
if __name__=='__main__':
 for p in sys.argv[1:] or ['3,2,4,1','4,2,4,1','5,2,4,1','3,3,4,1','4,3,4,1','5,3,4,1','5,4,4,1','3,2,5,1','4,2,5,1','5,2,5,1','4,2,4,3']:
    run(*map(int,p.split(',')))
