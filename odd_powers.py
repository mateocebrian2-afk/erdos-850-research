"""Reproduce the exact expansions and bounds in ODD_POWERS.md (Python + SymPy)."""
from fractions import Fraction as F
from math import gcd, lcm
import sympy as s
assert __debug__
m,r,v,z=s.symbols("m r v z")
Q=(m**2-1+r)*((m**2+r)**2-m**2)
def interval(poly, bounds):
    lo=hi=0
    for powers,c in s.Poly(s.expand(poly), *bounds).terms():
        a=b=c
        for e,(l,h) in zip(powers,bounds.values()):
            assert 0<=l<=h
            a*=l**e
            b*=h**e
        lo+=min(a,b)
        hi+=max(a,b)
    return lo,hi

def norm(expr,e):
    return s.expand(expr.subs(m,1/v)*v**e)

def enclosed(expr,box,low,high):
    l,h=interval(expr,box)
    assert low<l<=h<high,(l,h)
def ratios(k):
    u,c,t=[(m+i)**k/(m**3-m+r*(m+i)) for i in [-1,0,1]]
    return c,t-u,t+u-2*c

def certify(label,X,poly,lim,low,high):
    actual=s.cancel(X*Q)
    p,e=s.div(actual,s.expand(Q),m)
    assert s.expand(p-poly)==0
    assert s.degree(e,m)<=4
    box={v:(0,F(1,1000)),r:(0,lim)}
    # Test low*Q < m^2*e < high*Q.
    assert interval(norm(m*m*e-low*Q,6),box)[0]>0
    assert interval(norm(high*Q-m*m*e,6),box)[0]>0
    print(label,"polynomial part",s.collect(p,r))
    print("    m^2 times remainder in", (low,high), "for r <=",lim)
    return e

C,L,H=ratios(9)
X=220*C-20*m*L+(2*m*m+58)*H-63*L/m
certify("H9",H,72*m**4+324*m**2+492-(90*m**2+600)*r+110*r**2,F(1,20),300,514)
certify("X9",X,4*m**6+190*m**4-482*m**2-8018-286*r**2-4*r**3,F(1,20),-11600,-10000)
assert F(287*514+11600,160000)<1
C,L,H=ratios(11)
E=6*L/m-H
B=624*C-(48*m+231/m)*L+(4*m*m+172)*H
D=(468*m*m-1170)*C+(3*m**4+174*m*m+325)*H-(36*m**3+372*m)*L
certify("H11",H,110*m**6+770*m**4+1694*m**2+2024-(132*m**4+1254*m*m+4224)*r+(156*m*m+1898)*r**2-182*r**3,F(1,100),1900,2100)
certify("E11",E,22*m**6+1342*m**4+5962*m*m+9592-(12*m**4+1674*m*m+10992)*r+2002*r*r+14*r**3,F(1,100),9800,10300)
pb=8*m**8+646*m**6-2720*m**4-87596*m**2-188488
pd=6*m**10-108*m**8-2770*m**6+6008*m**4+114314*m**2+184400
eb=certify("B11",B,pb+120120*r+(1274-910*m*m)*r**2+(2068-8*m*m)*r**3+24*r**4,F(1,10**7),-210211,-210209)
ed=certify("D11",D,pd-168168*r+(4368*m*m+1664)*r**2+(-6*m**4+96*m*m-10136)*r**3+(18*m*m-270)*r**4-36*r**5,F(1,10**7),190805,190807)
db=-8*r*z**2+(1274*r+2068*r**2+24*r**3)*z
dd=(1664*r-10136*r**2-270*r**3-36*r**4)*z+(96*r+18*r**2)*z**2
fb=-910*z**2+120120*z-210210
fd=-6*z**3+4368*z**2-168168*z+190806
for X,p,e,f,delta in [(B,pb,eb,fb,db),(D,pd,ed,fd,dd)]:
    assert s.cancel(m*m*(X-p-e/Q)-(f-f.subs(z,0)+delta).subs(z,m*m*r))==0
tiny=F(1,10**7)
assert 2100*16**3<9000000
assert F(14,32)+F(10300*2100**2,12*10**10)<1
assert F(14,16)+F(10300*32**2,9000000*16)<1
assert F(14,16)+F(10300*32**2,12*10**10)<1
for d in [2100, None]:
    assert (F(2003,d)+F(10300*d,12*10**10) if d else
            F(2003*11000,12*10**10)+F(10300,11000))<1
assert F(11000,3*10**11)<tiny
assert 2*(911*11000**2+120121*11000+210211)<3*10**11
assert abs(fb.subs(z,1))>1000 and fb.subs(z,1)<0
assert fb.subs(z,2)>1000 and fb.subs(z,130)>1000 and fb.subs(z,131)<-1000
assert F(911)-8*tiny>910 and 1274*tiny+2068*tiny**2+24*tiny**3<1
assert -909*132**2+120121*132-210209<0
enclosed(db,{r:(0,tiny),z:(0,132)},-1,1)
enclosed(dd,{r:(0,tiny),z:(0,132)},-1,1)
enclosed(fd,{z:(F(17,10),F(19,10))},-130000,-50000)
enclosed(fd,{z:(130,131)},30000000,50000000)
assert fb.subs(z,F(17,10))<-2 and fb.subs(z,F(19,10))>2
assert 2*50000002<3*10**11

def limit(k,b,N,h):
    if k==9:
        return max(1+b**5*N,160000*b**4*N**2*(h//gcd(h,63)))
    w=b*N*(h//gcd(h,6))
    return max(9000000*b**10,12*10**10*b**4,3*10**11*b**2)*w**3
def check(m,n,k):
    P=m**3-m
    a,b=(n-m)//gcd(P,n-m),P//gcd(P,n-m)
    q=[F((m+i)**k,n+i) for i in [-1,0,1]]
    N=lcm(*(x.denominator for x in q))
    h=gcd(m,b)
    assert (N*(q[2]-q[0]))%(m//h)==0
    assert m*m<limit(k,b,N,h)
    if a!=b:
        assert a*(m*m-1)<b*N*abs(b-a)**((k-1)//2)
    else:
        assert 3*N>=m*m-m+1

tests=0
for m0 in list(range(2,202))+[999,1000,10**6,140000001,10**25+1]:
    p=m0**3-m0
    for gap in list(range(1,101))+[a*(p//b) for b in range(1,33) if p%b==0
        for a in (1,10*b,100*b,16*b**4,2100*b**3,11*m0*m0//20,10**80)]:
        for k in (9,11):
            check(m0,m0+gap,k)
        tests+=1
print("Pairs checked at both degrees:",tests)
for k in (9,11):
    for coprime in [False,True]:
        b=1
        while limit(k,b,1,1 if coprime else b)<=140000000**2: b+=1
        print("degree",k,"coprime" if coprime else "unrestricted gcd","through b =",b-1)
