"""Exact polynomial and interval certificates for DEGREE_13.md. Run with assertions."""
from fractions import Fraction as F
from math import gcd,lcm
import sympy as S
assert __debug__
m,r,v,z,t,s,j=S.symbols('m r v z t s j')
P=m**3-m
Q=(m**2-1+r)*((m**2+r)**2-m**2)
u,C,p=[(m+i)**13/(P+r*(m+i)) for i in (-1,0,1)]
L=p-u
H=p+u-2*C
forms={
'H':(4,H),
'V':(4,(-1545516634-65115810*m**2+7296912*m**4)*C+(2127711+10341264*m**2+2711299*m**4+21336*m**6)*H-(7163918*m+7454213*m**3+384048*m**5)*L),
'I':(2,32*C+(49+2*m**2)*H-(35/m+16*m)*L),
'J':(2,(392+272*m**2)*C+(511+100*m**2+m**4)*H-(280/m+316*m+16*m**3)*L),
'K':(3,(-47121620+15885786*m**2-7979256*m**4)*C+(-3440640-16467907*m**2-3113562*m**4-26076*m**6)*H+(12243826*m+10360227*m**3+443292*m**5)*L),
'M':(3,-835652*C+4079*(1+m**2)*H-8054*m*L),
'B':(1,240*C-15*m*L+(m**2+69)*H-119*L/m),
'G':(2,(360701472+24016512*m**2)*C+(1858556+4416876*m**2+88296*m**4)*H-(4996401*m+1412736*m**3)*L),
'E':(1,(-910320+718560*m**2)*C+(1214325+279140*m**2+2994*m**4)*H-(617491/m+833820*m+44910*m**3)*L),
'A':(0,630*C+(179+3*m**2)*H-(42*m+286/m)*L),
'U':(0,-420*C-82*H+(15*m+143/m)*L)}
def even_to_v(expr):
    out=0
    for term in S.expand(expr).as_ordered_terms():
        e=int(term.as_powers_dict()[m])
        assert e%2==0
        out+=term.subs(m,1)*v**(-e//2)
    return S.expand(out)
R={}
for name,(c,X) in forms.items():
    poly=S.Poly(S.cancel(Q*X),m,r,domain=S.ZZ)
    whole,rem=S.div(poly.as_expr(),S.expand(Q),m)
    assert S.degree(rem,m)<6
    keep=sum(a*m**i*r**d for (i,d),a in S.Poly(whole,m,r,domain=S.ZZ).terms() if d<=c)
    if name=="H": assert S.expand(whole).coeff(r,4)==272 and S.degree(whole,r)==4
    R[name]=even_to_v(S.expand(poly.as_expr()-Q*keep)/(m**6*r**c))
    assert S.expand(poly.as_expr()-Q*keep-m**6*r**c*R[name].subs(v,1/m**2))==0
print("Exact decompositions checked over the rationals.")
def box(label,X,ranges,low,high):
    lo=hi=0
    for powers,c in S.Poly(S.expand(X),*ranges).terms():
        a=b=c
        for e,(l,h) in zip(powers,ranges.values()):
            assert 0<=l<=h
            a*=l**e
            b*=h**e
        lo+=min(a,b)
        hi+=max(a,b)
    assert low<lo<=hi<high,(label,lo,hi)
    print(label, "in", (low,high))
T=140000000**2
V=(0,F(1,T))
box("q",even_to_v(Q/m**6),{v:V,r:(0,F(1,100))},F(999,1000),F(1001,1000))
box("H scaled",R['H']*r**4/v,{v:V,r:(0,F(1,100))},7500,8300)
# Split R_V = alpha*r + beta/z with t=v/r^2 and z=r/v.
rv=S.expand(R['V'].subs(v,t*r**2))
alpha=rv.subs(t,0)/r
beta=S.cancel((rv-alpha*r)/(t*r))
box("V alpha",alpha,{r:(0,F(1,10000))},150,160)
box("V beta",beta,{t:(0,F(1,175)),r:(0,F(1,10000))},1670000000,1690000000)
# M = alpha*r + beta/z, using t = 1/z
M=S.expand(R['M'].subs(v,t*r))
alpha=M.subs(t,0)/r
beta=S.cancel((M-alpha*r)/t)
box("M alpha",alpha,{r:(0,F(95,10**9))},9500000,9600000)
box("M beta",beta,{t:(0,F(1,35000000)),r:(0,F(95,10**9))},30000000,31000000)
# Here t=v*z^2, j=1/z, W>=1. All monomials have nonnegative powers.
Y=S.expand(51*R['I']-4*R['B'])
def to_tj(X):
    return S.cancel(X.subs({v:t*j**2,r:t*j}))
box("z*Y",to_tj(Y)/j,{t:(0,F(35_000_000**2,T)),j:(0,F(1,8_000_000))},-7600000,-7300000)
box("z*J corrected",(to_tj(R['J'])+152*t)/j,{t:(0,F(8_000_000**2,T)),j:(0,F(1,1_100_000))},-974000,-970000)
box("z*I",R['I'].subs({v:t*j**3,r:t*j**2})/j,{t:(0,F(1_100_000**3,T)),j:(0,F(1,200000))},-189000,-180000)
K=S.expand(to_tj(R['K'])/(t*j))
box("K error",S.cancel(K-28590/j-4454265200+14312530890*j),
    {j:(0,F(1,4)),t:(0,F(200000**2,T))},-50000000,50000000)
G=R['G'].subs(r,z*v)/v
G0=-108817890*z**2-3806610080*z+7074390330+375707640/z
box("G error",S.expand((G-G0)*z),{v:V,z:(2,4)},-100,100)
E=S.expand(z*R['E'].subs(r,z*v)/v)
E0=5988*z**4-9487632*z**3+876443568*z**2-1771589442*z-1234982
box("E error",E-E0,{v:V,z:(0,2)},-1,1)
box("E size",E,{v:V,z:(0,2)},-4000000000,4000000000)
A=S.expand(R['A'].subs(r,z*v))
box("A size",A,{v:V,z:(0,F(1,10**6))},-F(1,2),F(1,2))
# m^2*R_A = alpha*s + beta with s = m^2*z
Aa=S.cancel((A-A.subs(z,0))/z)
Ab=S.cancel(A.subs(z,0)/v)
box("A alpha",Aa,{v:V,z:(0,F(1,10**6))},340339,340341)
box("A beta",Ab,{v:V},-1195195,-1195193)
box("U scaled",R['U'].subs(r,s*v**2)/v,{s:(F(350,100),F(353,100)),v:V},-30000,-15000)

# All magnitudes below are upper bounds for the integer multiplier
# times the absolute normalized residual R, before dividing by q.
margin=F(999,1000)
eps=F(95,10**9)
assert F(8300*500**4,T)<margin
assert F(8300*10000**3,T)+272*F(1001,1000)/500<margin
assert T*eps**2>175
assert F(160,10000)+F(1690000000,T)/eps<margin
assert 9600000*eps+F(31000000,500000000)<margin
def check_convex(l,h,f):
    assert f(l)<margin and f(h)<margin
check_convex(35000000,500000000,lambda x:F(9600000*x,T)+F(31000000,x))
assert F(7600000,8000000)<margin
check_convex(1100000,8000000,lambda x:F(974000,x)+F(152*x*x,T))
assert F(189000,200000)<margin
assert 4454265200-F(14312530890,4)-50000000>0
assert F((28590*200000+4454265200+50000000)*200000,T)<margin
assert G0.subs(z,2)+100<0 and G0.subs(z,4)-100>-11000000000
assert F(11000000000,T)<margin
assert 5988*8+876443568*2<1771589442
assert F(4000000000*10**6,T)<margin
assert F(340341,10**6)+F(1195195,T)<margin
assert F(350,100)<F(1195193,340341)<F(1195195,340339)<F(353,100)
assert F(30000,T)<margin
print("All range endpoints and strict integer margins checked.")
# Numerical controls independent of the range estimates.
count=0
for m0 in list(range(2,202))+[140000000,10**12+1,10**30+1]:
    p0=m0**3-m0
    for gap in list(range(1,151))+[a*(p0//b) for b in range(1,25) if p0%b==0
        for a in (1,100*b,500*b,10000*b,10**7*b,m0**2,m0**4,10**50)]:
        n=m0+gap
        a,b=gap//gcd(p0,gap),p0//gcd(p0,gap)
        data=[F((m0+i)**13,n+i) for i in [-1,0,1]]
        N=lcm(*(x.denominator for x in data))
        assert N*(data[2]-data[0])%(m0//gcd(m0,b))==0
        assert m0**2<T*b**21*N**5
        if a!=b: assert a*(m0*m0-1)<b*N*(b-a)**6
        else: assert 3*N>=m0*m0-m0+1
        count+=1
print("Numerical controls on pairs:",count)
