"""Independent exact check using GMP integers and Python Fraction arithmetic.
All quantities are rational, no floating-point data are trusted."""
from fractions import Fraction as Q
import json, subprocess, math
from pathlib import Path
src=json.loads(Path('data34.json').read_text())
assert len(src)==16
P=subprocess.Popen(['./exact34'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
def cmd(*args):
 P.stdin.write(' '.join(map(str,args))+'\n');P.stdin.flush()
 return P.stdout.readline().strip()
def ratio(x,p,m=100000):
 return cmd('ratio',x.numerator,x.denominator,m,p)=='1'
def aff(x,b):
 den=math.lcm(x.denominator,b.denominator)
 return den,int(x*den),int(b*den)
def trap(M,G,zz,zstep,w,wstep,row,col):
 den,n=map(int,[]) if False else (0,0)
 res=cmd('trap',M,G,*aff(zz,zstep),*aff(w,wstep),*row,*(a for r in col for a in r))
 n,d=map(int,res.split());return Q(n,d)
B=Q('1.584964');BL=Q('1.5849624');rho=Q('0.9999');L=Q('0.6931471803');U=Q('0.6931471808')
aq=[Q(x,100) for x in [24,93,147,172,147,93,24]]
dq=[Q(x,100000) for x in [158018,192018,192018,158018]]
yc=[Q(x,100) for x in [-19,-7,7,19]]
xc=[Q(2*j-3,2) for j in range(4)]
M=48;degree=range(1,M+1);TMIN=263
def uc(n,j):
 if n==0:return 0
 if n==1:return int(j==0)
 return 2*int(j==n-1)+uc(n-2,j)
def dc(n,j):
 if n<=1:return 0
 return 2*(n-1)*uc(n-1,j)+dc(n-2,j)
def closed(n,j):
 if j>=n or (n-j)%2:return 0
 return (n*n-j*j)//(2 if j==0 else 1)
assert all(dc(n,j)==closed(n,j) for n in degree for j in range(M))
for i,row in enumerate(src):
 lo=Q(row['lo'],1000);hi=Q(row['hi'],1000);G=row['mesh'];CY=row['CY'];CT=row['CT']
 F=(Q('15.45135')+hi/2)/2
 cap=min(Q(1,33400),hi/TMIN);Rlo=Q('11.69');Rhi=Rlo+min(Q('.035'),1169*hi/TMIN)
 s=row['offsets'];li=row['slopes'];p=row['logpowers'];lam=[[Q(v,100000) for v in x] for x in li]
 assert 0<=lo<hi<=Q('.03') and G>0 and F>0
 for k in range(7):
  assert 1<=F/aq[k] and ratio(F/aq[k],p[k])
  v=[sum(lam[k][d-1]*d*closed(d,j) for d in degree) for j in range(M)]
  c=sum(abs(x) for x in v[1:])-v[0]
  assert c*(15/(2*F))**2<=CY and c*(Q(3,2)/(2*F))**2<=CT
 fac=sum(a*a/2*(Q(pk,100000)+3/(2*L)) for a,pk in zip(aq,p))
 par=sum(a*a for a in aq)*(1/rho-1)/(2*L)
 tangent=sum(lam[k][d-1]**2*d*U/(4*rho**d) for k in range(7) for d in degree)
 off=sum(a*Q(v,100000) for a,v in zip(aq,s))
 worst=None
 for R in [Rlo,Rhi]:
  for T in [lo,hi]:
   A=(R-T*BL/2)/15
   tr=Q(0)
   for j in range(4):
    y0=yc[j]-dq[j]/2;ystep=dq[j]/G
    zz=(T*xc[j]+15*y0)/(2*F);zstep=15*ystep/(2*F)
    assert -1<=zz<=1 and -1<=zz+G*zstep<=1
    w=B*y0-A*xc[j];wstep=B*ystep
    tr+=ystep*trap(M,G,zz,zstep,w,wstep,s,li)+dq[j]*CY*ystep**2/8+dq[j]*CY*cap**2/8
   total=Q('10.0304')*A+3*Q('7.21075')*B+fac+par+77*cap+Q('.000041')+tangent-off+tr+7*CT*(hi-lo)**2/8
   floor=Q('71.1041')+Q('1.209')*(R-Rlo)
   gap=total-floor
   assert gap<=Q('-.00005'),(i,R,T,gap)
   worst=gap if worst is None else max(worst,gap)
   print(i,R,T,'gap ceiling',(gap*10**6).__ceil__(),'/1000000',flush=True)
 print('SLAB',i,'worst gap ceiling',(worst*10**6).__ceil__(),'/1000000',flush=True)
P.stdin.close();assert P.wait()==0
print('All 64 exact corner checks passed.')
