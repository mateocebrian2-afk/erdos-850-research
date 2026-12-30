"""Exploratory (not a proof): T=0, R→11.69, no finite-size losses.
Use exact physical column lengths for final check in future certificate."""
from probe33 import *
for M in [32,48,64,80]:
  F=15.45135/2
  R=11.69;T=0
  _,(_,_,_,_,s,lam)=upper2(R,T,F=F,M=M,N=1800)
  s=np.rint((s-2.5)*100000).astype(int)/100000
  lam=np.rint(lam*100000).astype(int)/100000
  CY=ceil(np.max(np.sum(abs(lam)*(np.arange(1,M+1)**2*(np.arange(1,M+1)**2-1)/3),axis=1))*(15/(2*F))**2)
  powers=np.ceil(1000*np.log2(F/a)).astype(int)
  fac=.5*sum(a*a*(powers/1000+1.5/Llog))
  par=sum(a*a)*(1/rho-1)/(2*Llog)
  tangent=np.sum(lam**2*(np.arange(1,M+1))*Ulog/(4*rho**np.arange(1,M+1)))
  A=R/15; mesh=32768; trap=0
  for j in range(4):
    grid=np.linspace(-Dfull[j]/2,Dfull[j]/2,mesh+1);y=grid+Y[j]
    z=(T*X[j]+15*y)/(2*F)
    V=np.array([np.cos(k*np.arccos(np.clip(z,-1,1))) for k in range(1,M+1)])
    env=np.maximum(0,np.max(h[:,None]*(BU*y-A*X[j])+s[:,None]+lam@V,axis=0))
    trap+=Dfull[j]/mesh*(env.sum()-(env[0]+env[-1])/2)+Dfull[j]*CY*(Dfull[j]/mesh)**2/8
  total=10.0304*A+3*7.21075*BU+fac+par+.000041+tangent-a@s+trap
  print(M,'CY',CY,'limiting gap',total-71.1041,flush=True)
