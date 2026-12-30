import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import minimize
from math import log2,log
ln2=log(2)
def upper(R,aa,cols,heights,shifts,tfrac,mom=10,res=85,ret=False):
    W=len(aa);u=15
    cols=np.array(cols,dtype=float)
    x=np.repeat(cols,res)
    y=np.concatenate([((np.arange(res)+.5)/res-.5)*D+s for D,s in zip(heights,shifts)])
    weights=np.repeat(np.array(heights)/res,res)
    A=R/(u+tfrac*.5);t=tfrac*A/log2(3)
    F=max(abs(t*cols+u*shifts)+u*heights/2)/2
    z=(t*x+u*y)/(2*F);B=log2(3);h=np.arange(W)-(W-1)/2
    def tr(score):
        ix=np.argsort(score);sv=score[ix];wv=weights[ix]
        c=np.r_[0,np.cumsum(wv)];f=np.r_[0,np.cumsum(sv*wv)]
        ch=np.r_[0,np.cumsum(aa)]
        return h @ np.diff(np.interp(ch,c,f))
    cx=tr(A*x);cy=tr(-B*y)
    V=np.array([np.cos(i*np.arccos(np.clip(z,-1,1))) for i in range(1,mom+1)])
    c=np.array([.9999**i/(ln2*i) for i in range(1,mom+1)])
    basic=h[:,None]*(B*y-A*x)
    def obj(param):
        s=np.r_[param[:W-1],0.]
        lam=param[W-1:].reshape(W,mom)
        point=basic+s[:,None]+lam@V
        active=point.argmax(axis=0)
        f=point[active,np.arange(len(z))]@weights-aa@s+(lam**2/(4*c)).sum()
        gs=np.bincount(active,weights=weights,minlength=W)-aa
        gl=np.array([V[:,active==i]@weights[active==i] for i in range(W)])+lam/(2*c)
        return f,np.r_[gs[:-1],gl.ravel()]
    rs=minimize(obj,np.zeros(W-1+W*mom),jac=True,method='L-BFGS-B',options={'ftol':1e-10,'gtol':1e-4,'maxiter':450,'maxls':40})
    fac=.5*sum(aa**2*(np.log2(F/aa)+1.5/ln2))
    ans=cx+cy+rs.fun+fac
    if ret:return ans,(F,cx,cy,rs.fun,fac)
    return ans
def low(R,aa,cols,hgt,s=4):
    W=len(aa);L=max(aa);g=3-2.**(3-s);h=min(2*R,(g*W+R)/2+L)
    bi=W*h-max(h-L,0)**2/(2*g)-max(h-R-L,0)**2/(2*g)-W*L-(s-1)*sum(aa**2)/2
    bonus=0
    for p in (3,5):
        d={}
        for x,D in zip(cols,hgt):
            rr=round(x-min(cols))%p
            d[rr]=d.get(rr,0)+D
        C=np.array(list(d.values()));k=len(C)
        sq=sum(aa**2)/k+sum((C-W/k)**2)/W
        bonus+=(p*sq-sum(aa**2))/(2*(p-1))*log2(p)
    return bi+bonus
def run(W,H,s=4,fast=False):
 cols=np.arange(H)-(H-1)/2
 def unpack(x):
    R=x[0];na=(W-1)//2;nh=(H-1)//2
    t=x[1:1+na];a=np.r_[t,(W-2*sum(t)) if W%2 else W/2-sum(t),t[::-1]] if W%2 else np.r_[t,W/2-sum(t),W/2-sum(t),t[::-1]]
    v=x[1+na:1+na+nh];heights=np.r_[v,H*0+W-2*sum(v),v[::-1]] if H%2 else np.r_[v,W/2-sum(v),W/2-sum(v),v[::-1]]
    z=x[1+na+nh:];shifts=np.r_[z,0,-z[::-1]] if H%2 else np.r_[z,-z[::-1]]
    return R,a,heights,shifts
 def score(x):
    R,a,D,Y=unpack(x)
    if min(a)<.03 or min(D)<.03 or R<1 or R>30 or np.max(abs(Y))>2:return 10000
    return max(upper(R,a,cols,D,Y,T,mom=8,res=65) for T in (0,.5,1))-low(R,a,cols,D,s)
 if W==5 and H==4:
    x0=np.r_[8.444,.7033,1.1508,W/H,-.118,-.0394]
 else:
    x0=np.r_[W*1.7,np.ones((W-1)//2)*.8,np.ones((H-1)//2)*W/H,cols[:H//2]*.08]
 r=minimize(score,x0,method='Nelder-Mead',options={'maxiter':230 if not fast else 100,'xatol':.0003,'fatol':.0001})
 R,a,D,Y=unpack(r.x)
 vals=[upper(R,a,cols,D,Y,T,mom=20,res=180) for T in np.linspace(0,1,9)]
 lo=low(R,a,cols,D,s)
 print('SHAPE',W,H,s,'gap',max(vals)-lo,'approx',r.fun,'R,a,D,Y',R,a,D,Y,'lower',lo,'upper',vals,flush=True)
if __name__=='__main__':
 import sys
 for p in sys.argv[1:] or ['5,4,4','4,4,4','5,3,4','4,3,4','6,4,4','3,2,4','5,4,5','5,5,4']:
    run(*map(int,p.split(',')))
