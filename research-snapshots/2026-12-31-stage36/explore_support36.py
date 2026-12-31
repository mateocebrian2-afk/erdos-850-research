import numpy as np
from scipy.optimize import minimize
from math import log,log2
from itertools import product
ln2=log(2)
# density grid; dual for maximization of linear scores less moment penalties.
# Use fixed rho=.9999, exactly N/W box density apart from lower-order margin.
def bound(u,R,aa,H=3,tfrac=1,shift=0,mom=2,res=150,rho=.9999, ret=False):
    W=len(aa); D=W/H; x=np.repeat(np.arange(H)-(H-1)/2,res)
    y=np.tile(((np.arange(res)+.5)/res-.5)*D,H)
    A=R/(u+tfrac*.5);t=tfrac*A/log2(3)
    dy=y+shift*x
    v=abs(t+u*shift); F=((H-1)*v+u*D)/4
    z=(t*x+u*dy)/(2*F)
    B=log2(3);h=np.arange(W)-(W-1)/2;weight=D/res
    # max C_l and min C_m exact on gridded points
    def tr(score):
        seq=np.sort(score)
        start=0.;ans=0.
        f=np.cumsum(np.r_[0,seq])*weight
        for i,k in enumerate(aa):
            end=start+k/weight
            ans+=h[i]*(np.interp(end,np.arange(len(f)),f)-np.interp(start,np.arange(len(f)),f))
            start=end
        return ans
    cx=tr(A*x); cy=tr(-B*dy)
    V=np.array([np.cos(i*np.arccos(np.clip(z,-1,1))) for i in range(1,mom+1)])
    c=np.array([rho**i/(ln2*i) for i in range(1,mom+1)])
    basic=h[:,None]*(B*dy-A*x)
    # dual: -c S² <= lambda S + lambda²/4c; plus choose shift constants on each block
    def obj(param):
        s=np.r_[param[:W-1],0.]
        lam=param[W-1:].reshape(W,mom)
        point=basic+s[:,None]+lam@V
        active=point.argmax(axis=0)
        f=point[active,np.arange(len(z))].sum()*weight-aa@s+(lam**2/(4*c)).sum()
        # pointwise maximum; gradient
        grad_s=np.bincount(active,minlength=W)*weight-aa
        grad_lam=np.zeros((W,mom))
        for i in range(W):grad_lam[i]=V[:,active==i].sum(axis=1)*weight
        grad_lam+=lam/(2*c)
        return f,np.r_[grad_s[:-1],grad_lam.ravel()]
    resu=minimize(obj,np.zeros(W-1+W*mom),jac=True,method='L-BFGS-B',options={'ftol':1e-12,'gtol':1e-5,'maxiter':500,'maxls':50})
    ss=sum(aa**2)
    fac=.5*sum(aa**2*(np.log2(F/aa)+1.5/ln2))
    ans=cx+cy+resu.fun+fac
    if ret:return ans,(F,cx,cy,fac,resu.fun,resu.x)
    return ans
def low(u,R,aa,H,p,s=4):
    W=len(aa);L=max(aa)
    gamma=3-2.**(3-s);h=min(2*R,(gamma*W+R)/2+L)
    binary=W*h-max(h-L,0)**2/(2*gamma)-max(h-R-L,0)**2/(2*gamma)-W*L-(s-1)*sum(aa**2)/2
    primes=[p] if u==11 else [3,5]
    bonus=sum(aa**2)/2*sum(max(0,(k/(H*(k-1))-1/(k-1))*log2(k)) for k in primes)
    return binary+bonus
if __name__=='__main__':
 for u,p in [(11,11),(15,5)]:
    for H in [2,3,4]:
      for aa,R in [(np.array([.6,1.2,1.4,1.2,.6]),9.2),(np.array([.76,1.24,1.24,.76]),7.32),(np.array([.9,1.2,.9]),6.67)]:
       for mom in [2,4,8]:
        vals=[bound(u,R,aa,H,a,shift=0,mom=mom) for a in [0,.5,1]]
        print(u,H,aa,R,mom,np.round(vals,4),round(low(u,R,aa,H,p),4),round(max(vals)-low(u,R,aa,H,p),4),flush=True)
