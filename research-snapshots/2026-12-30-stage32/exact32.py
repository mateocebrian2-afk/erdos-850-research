"""Independent exact rational verification of the Lean table. No optimizers,
floating point numbers, or external dependencies."""
from fractions import Fraction as Q
import re
from pathlib import Path
src=Path(__file__).with_name('SlabData32.lean').read_text()
def nums(name, size):
    a=src.split(f'def {name} :',1)[1].split(':=',1)[1].split('\ndef ',1)[0].split('\nend ',1)[0]
    v=list(map(int,re.findall(r'-?\d+',a)))
    assert len(v)==size,(name,len(v),size)
    return v
N=26
S=nums('offsetsI',N*7); L=nums('slopesI',N*7*10); P=nums('logpowers',N*7)
CY=nums('curvatureY',N); CT=nums('curvatureT',N)
B=Q('1.584964'); rho=Q('0.9999'); lg=Q('0.6931'); ug=Q('0.6932')
alpha=[Q(v,100) for v in [24,93,147,172,147,93,24]]
dq=[Q(v,100000) for v in [158018,192018,192018,158018]]
ycol=[Q(v,100) for v in [-19,-7,7,19]]
xcol=[Q(2*j-3,2) for j in range(4)]
deg=range(1,11)
for i in range(N):
    lo=Q(22+i,100); hi=lo+Q(1,100)
    A=(Q('11.725')-lo*Q('1.5849624')/2)/15
    F=(Q('15.45135')+hi/2)/2
    s=[Q(S[i*7+k],100000) for k in range(7)]
    lam=[[Q(L[(i*7+k)*10+d-1],100000) for d in deg] for k in range(7)]
    p=P[i*7:(i+1)*7]
    assert 0<=A and 0<F
    for k in range(7):
        assert 1<=F/alpha[k] and (F/alpha[k])**1000<=2**p[k]
        c=sum(abs(lam[k][d-1])*d*d*(d*d-1)/3 for d in deg)
        assert c*(15/(2*F))**2<=CY[i] and c*(Q(3,2)/(2*F))**2<=CT[i]
    def env(j,y):
        yy=ycol[j]+y
        m=Q(0)
        base=[(k-3)*(B*yy-A*xcol[j])+s[k] for k in range(7)]
        for t in (lo,hi):
            z=(t*xcol[j]+15*yy)/(2*F)
            assert -1<=z<=1
            prev,cur=Q(1),z
            vv=[z]
            for d in range(2,11):
                prev,cur=cur,2*z*cur-prev
                vv.append(cur)
            for k in range(7):
                m=max(m,base[k]+sum(a*b for a,b in zip(lam[k],vv)))
        return m
    tr=Q(0)
    for j in range(4):
        step=dq[j]/512
        vals=[env(j,-dq[j]/2+k*step) for k in range(513)]
        tr+=step*(sum(vals)-(vals[0]+vals[-1])/2)+dq[j]*CY[i]*step**2/8+dq[j]*CY[i]/(8*33400**2)
    fac=sum(a*a/2*(Q(pk,1000)+3/(2*lg)) for a,pk in zip(alpha,p))
    par=sum(a*a for a in alpha)*(1/rho-1)/(2*lg)
    tan=sum(lam[k][d-1]**2*d*ug/(4*rho**d) for k in range(7) for d in deg)
    off=sum(a*b for a,b in zip(alpha,s))
    total=Q('10.0304')*A+3*Q('7.21127')*B+fac+par+Q(119,33400)+Q('0.00004')+tan-off+tr+7*CT[i]*(hi-lo)**2/8
    assert total<=Q('71.100'),(i,total)
    print(i, "exact certified upper bound", (total*10**6).__ceil__(), "/1000000", flush=True)
print('All 26 exact total checks passed.')
