"""Independent exact check using integer Chebyshev recurrence over a common denominator."""
import re
from pathlib import Path
from fractions import Fraction as Q
src=Path(__file__).with_name('Data33.lean').read_text()
def nums(name,size):
    data=src.split(f'def {name} :',1)[1].split(':=',1)[1].split('\ndef ',1)[0].split('\nend ',1)[0]
    v=list(map(int,re.findall(r'-?\d+',data)));assert len(v)==size,(name,len(v),size);return v
N=10;M=20
S=nums('offsetsI',N*7); L=nums('slopesI',N*7*M); P=nums('logpowers',N*7)
CY=nums('curvatureY',N);CT=nums('curvatureT',N);LO=nums('lowsI',N);HI=nums('highsI',N);MESH=nums('meshes',N)
B=Q('1.584964');rho=Q('0.9999');lg=Q('0.6931');ug=Q('0.6932')
alpha=[Q(v,100) for v in [24,93,147,172,147,93,24]]
dq=[Q(v,100000) for v in [158018,192018,192018,158018]]
yc=[Q(v,100) for v in [-19,-7,7,19]]
xc=[Q(2*j-3,2) for j in range(4)]
deg=range(1,M+1)
for i in range(N):
    lo=Q(LO[i],1000);hi=Q(HI[i],1000);F=(Q('15.45135')+hi/2)/2;mesh=MESH[i]
    s=[Q(S[i*7+k],100000) for k in range(7)]
    li=[L[(i*7+k)*M:(i*7+k+1)*M] for k in range(7)]
    lam=[[Q(v,100000) for v in row] for row in li]
    p=P[i*7:(i+1)*7]
    assert 0<=lo<hi<=Q('0.22') and F>0 and mesh>0
    for k in range(7):
        assert 1<=F/alpha[k] and (F/alpha[k])**1000<=2**p[k]
        c=sum(abs(lam[k][d-1])*d*d*(d*d-1)/3 for d in deg)
        assert c*(15/(2*F))**2<=CY[i] and c*(Q(3,2)/(2*F))**2<=CT[i]
    worst=None
    for R in [Q('11.69'),Q('11.725')]:
      for T in [lo,hi]:
        A=(R-T*Q('1.5849624')/2)/15
        assert A>=0
        def env(j,y):
            yy=yc[j]+y
            z=(T*xc[j]+15*yy)/(2*F);assert -1<=z<=1
            q,d=z.numerator,z.denominator
            pw=[d**k for k in range(M+1)]
            prev,cur=1,q;vv=[q*pw[M-1]]
            for k in range(2,M+1):
                prev,cur=cur,2*q*cur-d*d*prev
                vv.append(cur*pw[M-k])
            den=100000*pw[M]
            w=B*yy-A*xc[j]
            return max(Q(0),*((k-3)*w+s[k]+Q(sum(a*b for a,b in zip(li[k],vv)),den) for k in range(7)))
        tr=Q(0)
        for j in range(4):
            step=dq[j]/mesh
            vals=[env(j,-dq[j]/2+k*step) for k in range(mesh+1)]
            tr+=step*(sum(vals)-(vals[0]+vals[-1])/2)+dq[j]*CY[i]*step**2/8+dq[j]*CY[i]/(8*33400**2)
        fac=sum(a*a/2*(Q(pk,1000)+3/(2*lg)) for a,pk in zip(alpha,p))
        par=sum(a*a for a in alpha)*(1/rho-1)/(2*lg)
        tan=sum(lam[k][d-1]**2*d*ug/(4*rho**d) for k in range(7) for d in deg)
        off=sum(a*b for a,b in zip(alpha,s))
        total=Q('10.0304')*A+3*Q('7.21075')*B+fac+par+Q(77,33400)+Q('0.000041')+tan-off+tr+7*CT[i]*(hi-lo)**2/8
        target=Q('71.1039')+Q('1.209')*(R-Q('11.69'))
        assert total<=target,(i,R,T,total-target)
        gap=total-target
        worst=gap if worst is None else max(worst,gap)
        print(i, str(R),str(T),'gap ceiling', (gap*10**6).__ceil__(), "/1000000", flush=True)
    print('SLAB',i,'worst gap ceiling',(worst*10**6).__ceil__(),'/1000000',flush=True)
print('All 40 corner checks passed.')
