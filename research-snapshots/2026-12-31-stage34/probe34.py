"""Exploratory: tighten curvature via cancellation of second-derivative Chebyshev coefficients."""
import sys
sys.path.insert(0,"../libre33");sys.path.insert(0,"../libre32")
from probe33 import *
from numpy.polynomial.chebyshev import chebder
Lg=.6931471803;Ug=.6931471808
# h and λ represent score; only second derivatives matter for semiconvexity.
def check(lo,hi,M,N=1800,mesh=4096,ratioDen=10000, verbose=True):
  Rlo=11.69
  Rhi=11.69+min(.035,1169*hi/181)
  Kinv=min(1/33400,hi/181)
  F=(15.45135+.5*hi)/2
  _,(_,_,_,_,s,lam)=upper2((Rlo+Rhi)/2,(lo+hi)/2,F=F,M=M,N=N)
  si=np.rint((s-2.5)*100000).astype(int);li=np.rint(lam*100000).astype(int);s=si/100000;lam=li/100000
  pol=np.array([chebder(np.r_[0,x],m=2) for x in lam])
  C_old=np.max(np.sum(abs(lam)*(np.arange(1,M+1)**2*(np.arange(1,M+1)**2-1)/3),axis=1))
  C_new=np.max(np.sum(abs(pol[:,1:]),axis=1)-pol[:,0])
  CY=ceil(C_new*(15/(2*F))**2);CT=ceil(C_new*(1.5/(2*F))**2)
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
        assert np.max(abs(z))<=1+1e-10
        V=np.array([np.cos(k*np.arccos(np.clip(z,-1,1))) for k in range(1,M+1)])
        env=np.maximum(0,np.max(h[:,None]*(BU*y-A*X[j])+s[:,None]+lam@V,axis=0))
        trap+=Dfull[j]/mesh*(env.sum()-(env[0]+env[-1])/2)+Dfull[j]*CY*(Dfull[j]/mesh)**2/8+Dfull[j]*CY*Kinv**2/8
      total=10.0304*A+3*7.21075*BU+fac+par+77*Kinv+.000041+tangent-a@s+trap+7*CT*(hi-lo)**2/8
      floor=71.1041+1.209*(R-11.69)
      gs.append(total-floor)
  if verbose: print(lo,hi,M,mesh,'floor gap',max(gs),'all',gs,'C old/new',C_old,C_new,'CY CT',CY,CT,flush=True)
  return si,li,pp,CY,CT,gs
if __name__=='__main__':
  for lo,hi in [(0,.001),(.001,.002),(.002,.003),(.003,.004),(.004,.005),(.005,.007),(.007,.009),(.009,.011),(.011,.013),(.013,.015),(.015,.018),(.018,.021),(.021,.025),(.025,.03)]:
    check(lo,hi,48,mesh=4096)
