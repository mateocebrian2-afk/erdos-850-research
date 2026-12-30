"""Exploratory corner certificates with exact finite-size corrections."""
import sys
sys.path.insert(0,"../libre32")
from upper32 import *
from math import ceil
Dfull=np.array([1.58018,1.92018,1.92018,1.58018])
BU=1.584964;BL=1.5849624; Llog=.6931; Ulog=.6932
def cert(lo,hi,M,mesh=4096):
 F=(15.45135+.5*hi)/2
 mid=(lo+hi)/2
 _,(_,_,_,_,s,lam)=upper2(11.7075,mid,F=F,M=M,N=1200)
 s=np.rint((s-2.5)*100000).astype(int);lam=np.rint(lam*100000).astype(int)
 sQ=s/100000;lamQ=lam/100000
 CY=ceil(np.max(np.sum(abs(lamQ)*(np.arange(1,M+1)**2*(np.arange(1,M+1)**2-1)/3),axis=1))*(15/(2*F))**2)
 CT=ceil(CY/100)
 powers=np.ceil(1000*np.log2(F/a)).astype(int)
 fac=.5*sum(a*a*(powers/1000+1.5/Llog))
 par=sum(a*a)*(1/rho-1)/(2*Llog)
 tangent=np.sum(lamQ**2*(np.arange(1,M+1))*Ulog/(4*rho**np.arange(1,M+1)))
 gaps=[]
 for R in [11.69,11.725]:
  for T in [lo,hi]:
   A=(R-T*BL/2)/15
   trap=0
   for j in range(4):
    grid=np.linspace(-Dfull[j]/2,Dfull[j]/2,mesh+1);y=grid+Y[j]
    z=(T*X[j]+15*y)/(2*F)
    V=np.array([np.cos(k*np.arccos(np.clip(z,-1,1))) for k in range(1,M+1)])
    env=np.maximum(0,np.max(h[:,None]*(BU*y-A*X[j])+sQ[:,None]+lamQ@V,axis=0))
    trap+=Dfull[j]/mesh*(env.sum()-(env[0]+env[-1])/2)
   err=sum(Dfull*CY*(Dfull/mesh)**2/8+Dfull*CY/(8*33400**2))+7*CT*(hi-lo)**2/8
   # recover 52.5 K log3 from shifted arithmetic offset: subtract from vertical upper.
   # factorial gain 6*Mblock*log2 -> 42K log2, so 119 becomes 77.
   total=10.0304*A+3*7.210746*BU+fac+par+77/33400+.00004+tangent-a@sQ+trap+err
   floor=71.1041+1.209*(R-11.69)
   gaps.append(total-floor)
 print(lo,hi,M,mesh,'gaps',gaps,'max',max(gaps),'CY CT',CY,CT,flush=True)
 return s,lam,powers,CY,CT,gaps
if __name__=='__main__':
 for lo,hi in [(0,.001),(0,.002),(0,.005),(.005,.01),(.01,.02),(.02,.04),(.04,.08),(.08,.14),(.14,.22)]:
  for M in [20,32,48,64] if lo<.01 else [20,32]:
   cert(lo,hi,M)
