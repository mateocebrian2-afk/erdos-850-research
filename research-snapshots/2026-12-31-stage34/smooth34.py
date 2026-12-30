"""Smoothed convex dual minimization, annealed and symmetrized. Exploratory only."""
import sys
sys.path.insert(0,"../libre33");sys.path.insert(0,"../libre32")
from probe34 import *
from scipy.special import logsumexp
from scipy.optimize import minimize
TMIN=263
def smooth(R,T,F,M=48,N=1200,warm=None,temps=(.002,.0005,.0001,.00002)):
 A=(R-B*T/2)/15
 xx=np.repeat(X,N)
 yy=np.concatenate([((np.arange(N)+.5)/N-.5)*d+s for d,s in zip(D,Y)])
 wt=np.repeat(D/N,N)
 z=(T*xx+15*yy)/(2*F)
 V=np.cos(np.arange(1,M+1)[:,None]*np.arccos(np.clip(z,-1,1))[None,:])
 cs=rho**np.arange(1,M+1)/(ln2*np.arange(1,M+1))
 basic=h[:,None]*(B*yy-A*xx)
 parity=(-1)**np.arange(1,M+1)
 # independent variables: outer three pairs, middle even entries only
 # offsets s_6=s_0=0 fixes the gauge (using normalization later).
 # Keep four offsets with sum gauge via the default last = 0 representation.
 # Simpler full parameters, symmetrize after minimization.
 def objective(param,temp):
  s=np.r_[param[:6],0]; lam=param[6:].reshape(7,M)
  point=basic+s[:,None]+lam@V
  lse=logsumexp(point/temp,axis=0)
  f=temp*(lse@wt)-a@s+np.sum(lam**2/(4*cs))
  wta=np.exp(point/temp-lse[None,:])*wt
  gs=wta.sum(axis=1)-a
  gl=wta@V.T+lam/(2*cs)
  return f,np.r_[gs[:6],gl.ravel()]
 if warm is None:
  _,(_,_,_,_,s,lam)=upper2(R,T,F=F,M=M,N=min(N,1200))
  warm=np.r_[s[:6]-s[6],lam.ravel()]
 for temp in temps:
  opt=minimize(objective,warm,args=(temp,),jac=True,method='L-BFGS-B',options={'ftol':1e-14,'gtol':1e-8,'maxiter':600,'maxls':50,'maxcor':30})
  warm=opt.x
 # mirror of an optimizer is another optimizer; average exactly
 s=np.r_[warm[:6],0];s=(s+s[::-1])/2;s-=s[-1]
 lam=warm[6:].reshape(7,M);lam=(lam+lam[::-1]*parity)/2
 return s,lam,np.r_[s[:6],lam.ravel()]
def eval_candidate(lo,hi,M,s,lam,mesh=8192,ratioDen=100000):
 Rlo=11.69;Rhi=11.69+min(.035,1169*hi/TMIN);Kinv=min(1/33400,hi/TMIN)
 F=(15.45135+.5*hi)/2
 si=np.rint((s-2.5)*100000).astype(int);li=np.rint(lam*100000).astype(int);s=si/100000;lam=li/100000
 pol=np.array([chebder(np.r_[0,x],m=2) for x in lam])
 C=np.max(np.sum(abs(pol[:,1:]),axis=1)-pol[:,0]);CY=ceil(C*(15/(2*F))**2);CT=ceil(C*(1.5/(2*F))**2)
 pp=np.ceil(ratioDen*np.log2(F/a)).astype(int)
 fac=.5*sum(a*a*(pp/ratioDen+1.5/Lg));par=sum(a*a)*(1/rho-1)/(2*Lg)
 tangent=np.sum(lam**2*(np.arange(1,M+1))*Ug/(4*rho**np.arange(1,M+1)))
 gs=[]
 for R in [Rlo,Rhi]:
  for T in [lo,hi]:
   A=(R-T*BL/2)/15
   trap=0
   for j in range(4):
    grid=np.linspace(-Dfull[j]/2,Dfull[j]/2,mesh+1);y=grid+Y[j]
    z=(T*X[j]+15*y)/(2*F)
    V=np.cos(np.arange(1,M+1)[:,None]*np.arccos(np.clip(z,-1,1))[None,:])
    env=np.maximum(0,np.max(h[:,None]*(BU*y-A*X[j])+s[:,None]+lam@V,axis=0))
    trap+=Dfull[j]/mesh*(env.sum()-(env[0]+env[-1])/2)+Dfull[j]*CY*(Dfull[j]/mesh)**2/8+Dfull[j]*CY*Kinv**2/8
   total=10.0304*A+3*7.21075*BU+fac+par+77*Kinv+.000041+tangent-a@s+trap+7*CT*(hi-lo)**2/8
   gs.append(total-(71.1041+1.209*(R-11.69)))
 return si,li,pp,CY,CT,gs
def run(lo,hi,M,N=1200,warm=None,mesh=8192):
 Rlo=11.69;Rhi=11.69+min(.035,1169*hi/TMIN);F=(15.45135+.5*hi)/2
 s,lam,w=smooth((Rlo+Rhi)/2,(lo+hi)/2,F,M,N,warm)
 out=eval_candidate(lo,hi,M,s,lam,mesh)
 print(lo,hi,M,'gap',max(out[-1]),'CY CT',out[-3:-1],flush=True)
 return out,w
if __name__=='__main__':
 import time
 for M in [48,64,80]:
  w=None
  for lo,hi in [(0,.001),(.001,.002),(.002,.003),(.003,.004),(.004,.005),(.005,.007),(.007,.009),(.009,.011)]:
   out,w=run(lo,hi,M,1200,w)
