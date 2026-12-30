"""Generate exact rational data for the first large-T analytical slabs.
Numerical optimizer only proposes coefficients; Lean checks all inequalities."""
from upper32 import *
from math import ceil
from fractions import Fraction
R=11.725; BU=1.584964; BL=1.5849624; Llog=.6931; Ulog=.6932
Dfull=np.array([1.58018,1.92018,1.92018,1.58018])
M=10; mesh=512
# slabs [.22,.23] through [.47,.48]; use conservative .24 initially if necessary.
start=22; count=48-start
out=[]; totals=[]
for i in range(count):
 low=(start+i)/100;high=(start+i+1)/100
 A=(R-low*BL/2)/15
 F=(15.45135+.5*high)/2
 mid=(low+high)/2
 _,(_,_,_,_,s,lam)=upper2(15*A+B*mid/2,mid,F=F,M=M,N=800)
 s=np.rint((s-2.5)*100000).astype(int);lam=np.rint(lam*100000).astype(int)
 sQ=s/100000;lamQ=lam/100000
 CY=ceil(np.max(np.sum(abs(lamQ)*(np.arange(1,M+1)**2*(np.arange(1,M+1)**2-1)/3),axis=1))*(15/(2*F))**2)
 CT=ceil(CY/100)
 powers=np.ceil(1000*np.log2(F/a)).astype(int)
 fac=.5*sum(a*a*(powers/1000+1.5/Llog))
 par=sum(a*a)*(1/rho-1)/(2*Llog)
 tangent=np.sum(lamQ**2*(np.arange(1,M+1))*Ulog/(4*rho**np.arange(1,M+1)))
 trap=0
 for j in range(4):
  grid=np.linspace(-Dfull[j]/2,Dfull[j]/2,mesh+1)
  y=grid+Y[j]
  vals=[]
  for T in (low,high):
   z=(T*X[j]+15*y)/(2*F)
   V=np.array([np.cos(k*np.arccos(np.clip(z,-1,1))) for k in range(1,M+1)])
   vals.append(np.max(h[:,None]*(BU*y-A*X[j])+sQ[:,None]+lamQ@V,axis=0))
  env=np.maximum(0,np.maximum(*vals))
  trap+=Dfull[j]/mesh*(env.sum()-(env[0]+env[-1])/2)
 err=sum(Dfull*CY*(Dfull/mesh)**2/8+Dfull*CY/(8*33400**2))+7*CT*(high-low)**2/8
 total=10.0304*A+3*7.21127*BU+fac+par+119/33400+.00004+tangent-a@sQ+trap+err
 print(i,low,high,total,'gap',total-71.1041,'curv',CY,CT,'trap',trap,flush=True)
 out.append((s,lam,powers,CY,CT))
 totals.append(total)
def vec(xs):return '!['+','.join(str(int(x)) for x in xs)+']'
print('MAX',max(totals),flush=True)
with open('SlabData32.lean','w') as f:
 f.write('import Cheb32\nimport Log32\nnamespace Cubic850.N32.Slabs\n')
 f.write('def offsetsI : Fin %d → Fin 7 → ℤ := ![\n'%count+',\n'.join(vec(s) for s,_,_,_,_ in out)+']\n')
 f.write('def slopesI : Fin %d → Fin 7 → Fin 10 → ℤ := ![\n'%count+',\n'.join('!['+','.join(vec(row) for row in lam)+']' for _,lam,_,_,_ in out)+']\n')
 f.write('def logpowers : Fin %d → Fin 7 → ℕ := ![\n'%count+',\n'.join(vec(p) for _,_,p,_,_ in out)+']\n')
 f.write('def curvatureY : Fin %d → ℕ := '%count+vec([cy for _,_,_,cy,_ in out])+'\n')
 f.write('def curvatureT : Fin %d → ℕ := '%count+vec([ct for _,_,_,_,ct in out])+'\n')
 f.write('end Cubic850.N32.Slabs\n')
