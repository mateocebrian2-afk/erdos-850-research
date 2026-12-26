"""Independent checks for PRIMITIVE_PAIRS.md (Claude review)."""
from sympy import symbols, Function, simplify, diff, Matrix, Rational, series, binomial, Poly, factorint, expand, gcd, cancel
from math import comb, gcd as igcd
import random
X,s,al=symbols('X s alpha')
Q=Function('Q')(X)
L=lambda y,b: X*(1+X)*diff(y,X,2)+(-2*s+(1-2*s-b)*X)*diff(y,X)+s*(s+b)*y
# 1. If Q solves L_{-alpha}, then (1+X)^alpha Q solves L_{alpha}: L_a[fQ] = f*L_{-a}[Q].
f=(1+X)**al
print("ODE transfer:", simplify(expand((L(f*Q,al)-f*L(Q,-al))/f))==0)
# 2. Padé [s/s] of (1+X)^a from linear algebra equals P_s/Q_s (note's formulas).
def note_pq(s_,a):
    P=sum(binomial(s_+a,h)*comb(2*s_-h,s_)*X**h for h in range(s_+1))
    Qp=sum(binomial(s_-a,h)*comb(2*s_-h,s_)*X**h for h in range(s_+1))
    return expand(P),expand(Qp)
def pade_la(s_,a):
    c=[binomial(a,i) for i in range(2*s_+1)]
    qs=symbols('q1:%d'%(s_+1))
    qv=[1]+list(qs)
    eqs=[sum(qv[j]*c[i-j] for j in range(s_+1) if 0<=i-j) for i in range(s_+1,2*s_+1)]
    from sympy import solve
    sol=solve(eqs,qs,dict=True)[0]
    qv=[1]+[sol[q] for q in qs]
    pv=[sum(qv[j]*c[i-j] for j in range(min(i,s_)+1)) for i in range(s_+1)]
    C=comb(2*s_,s_)
    return C*sum(p*X**i for i,p in enumerate(pv)),C*sum(q*X**i for i,q in enumerate(qv))
ok=True
for a in (Rational(1,3),Rational(2,5),Rational(3,7)):
    for s_ in range(1,6):
        P,Qn=note_pq(s_,a);P2,Q2=pade_la(s_,a)
        ok&= simplify(P*Q2-P2*Qn)==0
print("Pade = linear-algebra [s/s] approximant:",ok)
# 3. Table rows recomputed with homogeneous forms from the linear-algebra Padé.
n,d=symbols('n d')
def form(poly,c):
    pp=Poly(poly,X);deg=s_now
    return expand(c*sum(pp.coeff_monomial(X**i)*d**i*n**(deg-i) for i in range(deg+1)))
rows=[(3,1,1,Rational(3,2)),(3,1,2,9),(3,1,3,Rational(81,20)),(5,2,1,5)]
prev={}
for k,j,s_now,c in rows:
    a=Rational(j,k);P,Qn=pade_la(s_now,a)
    Pf,Qf=form(P,c),form(Qn,c)
    assert all(t.is_integer for t in Poly(Pf,n,d).coeffs()+Poly(Qf,n,d).coeffs())
    l1=Qf.subs(n,0);l2=Pf.subs(n,-d)
    p0,q0=prev.get((k,j),(1,1))
    det=expand(Pf*q0-Qf*p0)
    prev[(k,j)]=(Pf,Qf)
    UV=Poly(expand((n+d)**j*Qf**k-n**j*Pf**k),n,d)
    e=UV.degree(n);w=UV.coeff_monomial(n**e*d**(2*s_now+1))
    print((k,j,s_now),"Q(0,d)=",l1," P(-d,d)=",l2," det=",det," min coeff",min(UV.coeffs())," lead",w,"n^%d"%e)
# 4. Pell gcd lemma: odd primes of X_g^2-1 = common odd primes of X_h^2-1, X_l^2-1.
def fund(D):
    y=1
    while True:
        t=1+D*y*y;x=int(t**0.5)
        while x*x<t:x+=1
        while x*x>t:x-=1
        if x*x==t:return x,y
        y+=1
def Xj(D,T,U,j):
    a,b=1,0
    for _ in range(j):a,b=a*T+D*b*U,a*U+b*T
    return a
random.seed(1);bad=0;cnt=0
for D in (2,3,5,6,7,10,11,13,14,15,17,21,30):
    T,U=fund(D)
    for h in range(1,9):
        for l_ in range(1,9):
            g=igcd(h,l_)
            op=lambda v:{p for p in factorint(v*v-1) if p>2}
            if op(Xj(D,T,U,g))!=op(Xj(D,T,U,h))&op(Xj(D,T,U,l_)):bad+=1
            cnt+=1
print("Pell gcd lemma:",cnt,"cases, failures",bad)
