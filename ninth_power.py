"""Exact checks for NINTH_POWER.md. Run with assertions enabled and SymPy."""
from math import gcd, lcm
from fractions import Fraction as F
import sympy as s

assert __debug__
m, r, z = s.symbols('m r z')
Q = (m*m-1+r)*((m*m+r)**2-m*m)
P = m**3-m
T = [(m+i)**9/(P+r*(m+i)) for i in (-1,0,1)]
C = T[1]
L = T[2]-T[0]
H = T[2]+T[0]-2*C
A = 110*C-10*m*L+(m*m+22)*H
h = 72*m**4+324*m**2+492
p = 2*m**6+158*m**4+3350*m*m+6344
R = (m**4*(510-1530*r+990*r**2-132*r**3)
     +m**2*(-510+2040*r-3006*r**2+1716*r**3-240*r**4)
     -2*r+494*r**2-1092*r**3+710*r**4-110*r**5)
U = (-m**6*r*(4620+220*r+2*r**2)
     +m**4*(6720-6930*r-7876*r**2-158*r**3)
     +m**2*(-6720+18378*r-14608*r**2-3350*r**3)
     -44*r+6388*r**2-6344*r**3)
W = (m**8*r**2*(660+6*r)+m**6*r*(-43890-1012*r+474*r**2)
     +m**4*(58380-59334*r-73216*r**2-1038*r**3)
     +m**2*(-58380+161412*r-127468*r**2-30864*r**3)
     -308*r+55916*r**2-55608*r**3)
assert s.cancel(Q*(H-h+90*m*m*r+600*r-110*r*r)-R)==0
assert s.cancel(Q*(A-p)-U)==0
assert s.cancel(Q*(154*(H-h)+20160-3*m*m*(A-p))-W)==0
print("Three polynomial identities verified over Q(m,r).")

# Rational interval enclosure of a polynomial in nonnegative variables.
def enclosure(poly, bounds):
    lo = hi = 0
    for powers, c in s.Poly(poly, *bounds).terms():
        a = b = c
        for e, (low, high) in zip(powers, bounds.values()):
            assert 0 <= low <= high
            a *= low**e
            b *= high**e
        lo += min(a,b)
        hi += max(a,b)
    return lo,hi

v = s.symbols('v')
def norm(poly, degree):
    return s.expand(poly.subs(m,1/v)*v**degree)
box = {v:(0,F(1,1000)),r:(0,F(1,100))}
ql,qh = enclosure(norm(Q,6),box)
rl,rh = enclosure(norm(R,4),box)
assert ql>F(999,1000) and qh<F(1001,1000) and 490<rl<=rh<512
assert rh < 520*ql
box[r]=(0,F(1,5000))
base = norm(U+m**6*r*(4620+220*r+2*r**2),4)
bl,bh = enclosure(base,box)
assert 6718<bl<=bh<6721
assert 4621*F(145,100)<bl and bh<4620*F(146,100)
wscaled = norm(W-m**8*r**2*(660+6*r)-m**6*r*(-43890-1012*r+474*r**2),4)
wscaled += (660+6*r)*z*z+(-43890-1012*r+474*r**2)*z
wl,wh = enclosure(wscaled,{**box,z:(F(145,100),F(146,100))})
assert -5000<wl<=wh<-3000
assert F(110,120)+F(520*120,7500000)<1
assert F(110,5000)+F(520*5000,7500000)<1
assert (F(4621,5000)+F(6721,7500000))*1000/999 < 1
assert F(5000,7500000)*1000/999 < 1
assert 520*120**2 < 7500000
print("Integer-coefficient estimates verified with rational intervals.")

def check(m,n):
    P=m**3-m
    D=n-m
    a,b=D//gcd(P,D),P//gcd(P,D)
    ratios = [F((m+i)**9,n+i) for i in (-1,0,1)]
    N=lcm(*(q.denominator for q in ratios))
    assert m*m < 7500000*b**7*N**3
    if a!=b:
        g=gcd(m,n)
        assert (b-a)**4 % gcd(n//g,g**8)==0
        assert a*(m*m-1)<b*N*(b-a)**4
    else:
        assert 3*N>=m*m-m+1
    r=F(b,a)
    c,e,f=[a*q/b for q in ratios]
    H=c+f-2*e
    A=110*e-10*m*(f-c)+(m*m+22)*H
    assert (b*N*A).denominator==(b*N*H).denominator==1
    return 1

count=sum(check(m,m+d) for m in range(2,202) for d in range(1,201))
for m in [2,3,7,30,121,999,1000,10**5,140000001,10**22+1,10**63+1]:
    P=m**3-m
    for b in range(1,37):
        if P%b: continue
        for a in [1,b,2*b,99*b,100*b,120*b**3,5000*b*b,11*m*m*b//16,10**80+1]:
            count+=check(m,m+a*(P//b))
print("Numerical controls on arbitrary pairs:",count)
M=140000000
for b in (1,2,3,10,22,23):
    q=1
    while 7500000*b**7*q**3<=M*M:
        q+=1
    print("b =",b,"minimum N from m > 140000000:",q)
