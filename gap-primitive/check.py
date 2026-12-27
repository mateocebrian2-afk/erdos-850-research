"""Finite verifications for gap-primitive. Python 3 and SymPy."""
from math import gcd, isqrt, prod
from fractions import Fraction
from itertools import product
import sympy as sp


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def equal(x, y):
    check(sp.simplify(x-y) == 0, x, y)


def constants():
    s, K, b, A, c = sp.symbols("s K b A c", positive=True)
    opt = b*(K+b)/(K+2*b)
    cost = K*(1-s)**2+b*(1+(2*s-1)**2)/2
    equal(cost-opt, (K+2*b)*(s-(K+b)/(K+2*b))**2)
    equal((A-4*c)**2+c**2-A**2/17,17*(c-4*A/17)**2)
    Q=sp.Rational
    for v, target in [
        (Q(3,8),[Q(11,112),Q(377,3832),Q(25,248),Q(9,53648),
                 Q(549,1568),Q(331,1568),Q(431,784)]),
        (Q(3,5),[Q(8,55),Q(55,377),Q(19,125),Q(9,20735),
                 Q(306,605),Q(149,484),Q(481,605)])
    ]:
        base,new,fixed=[opt.subs({b:v,K:t})/3 for t in (1,1+v/34,1+v/2)]
        z=(1+v)/(1+2*v)
        P=(1-z)**2/2
        R=3*v*(1+(2*z-1)**2)/4-P
        vals=[base,new,fixed,new-base,R,R-2*base+5*P/2,2*R-2*base+2*P]
        check(vals==target and fixed>new>base, vals)
        print("b =", v, "baseline, auxiliary, bounded, gain, R, B_h, B_i B_j:", *vals)


def pointwise():
    # z=1 by homogeneity. f_U and f_V need only be known through their sum.
    total=0
    for b in (Fraction(3,8),Fraction(3,5)):
        for i,j in product(range(41),repeat=2):
            w,op=Fraction(i,20),Fraction(j,20)
            if w+op<1:
                continue
            minUV=max(1,2*(1-min(w,op)))
            paid=2*(w+op)+b*minUV
            check(paid+2*op>=2+2*b)
            for k in range(11):
                c=Fraction(k,40)
                if w>=1-2*c:
                    check(paid>=2+b+b*(1-4*c),w,op,c)
                    total+=1
    print("Pointwise inequalities on rational grid:",total,"instances")


def trace(r,t):
    a,b=2,t
    for _ in range(r):
        a,b=b,t*b-a
    return a


def polynomials():
    t,X,M,N,Z,R=sp.symbols('t X M N Z R')
    for r in range(3,22,2):
        for sig in (-1,1):
            P=trace(r,sp.Poly(t,t)).as_expr()
            check(P.subs(t,2*sig)==2*sig)
            check(sp.expand(X**r*(P-2*sig).subs(t,X+1/X) - (X**r-sig)**2)==0)
            equal(X*(X+1/X-2*sig), (X-sig)**2)
    for k in (-1,1):
        a,b=(-2,-1) if k==1 else (1,2)
        F=(M-N)**2-R*(M+a)*(M+b)
        for w,op in [(M,N),(N,M)]:
            special=F.subs(op,0)
            check(sp.cancel((F-special)/op).is_polynomial())
            for h in (a,b):
                sig=1 if h>0 else -1
                val=abs(h)*(X+1/X-2*sig)/4
                p=sp.Poly(sp.cancel(16*X**2*special.subs(w,val)), X,R)
                check(p.degree(X)==4 and p.as_expr().subs(X,0)!=0)
                check(all(z.is_Integer for z in p.coeffs()))
    for v,w in product(range(1,81),repeat=2):
        c=max(2*min(v,w)-w,0)
        f=max(w-2*v,0)
        check((c+f==0)==(w==2*v))
        check((c+w)==(f+2*min(v,w)))
        if v<=w:
            check(2*v-w<=c)
    print("Trace ratios, both opposite substitutions, integral quartics, 6400 valuation pairs: OK")


def sf(n):
    return int(prod(p for p,r in sp.factorint(n).items() if r%2))


def primitive(t):
    # A proper positive unit power has trace P_j(v), v>=3.
    for j in range(2,t.bit_length()+1):
        if trace(j,3)>t:
            break
        for v in range(3,isqrt(t+2)+1):
            if trace(j,v)==t:
                return False
    return True


def pell():
    pairs=levels=unchecked=0
    for l in range(3,29):
        if not primitive(4*l+2):
            continue
        D=sf(l*(l+1))
        C=2*l+1
        S=2*isqrt(l*(l+1)//D)
        check(C*C-D*S*S==1)
        for gap in range(1,l):
            # The aligned representation theorem uses only the indicated
            # consecutive pair and algebra. Global support matching is not tested.
            Z=prod(h//gcd(h,(h-gap)**2) for h in (l,l+1))
            U=Z*(l-gap)**2//l
            V=Z*(l+1-gap)**2//(l+1)
            Q=V-U
            d,e=sf(U),sf(V)
            u0,v0=isqrt(U//d),isqrt(V//e)
            check(gcd(U,V)==1 and d*e==D and Q>0)
            third=e*(C*v0+S*d*u0)**2
            reflected=V+4*Z*gap
            check(e*(C*v0-S*d*u0)**2==reflected)
            check(V<reflected<third)
            expected=[V,reflected,third]
            found=[]
            for v in range(1,isqrt(third//e)+1):
                a=e*v*v-Q
                if a<d:
                    continue
                u=isqrt(a//d)
                if d*u*u!=a:
                    continue
                same=((v0*u-u0*v)%Q==0 or (v0*u+u0*v)%Q==0)
                if same:
                    found.append(e*v*v)
                else:
                    unchecked+=1
            check(found==expected,l,gap,found,expected)
            levels+=len(found)
            pairs+=1
    print("Aligned Pell levels:",levels,"across",pairs,"local pairs")
    print("Extra representations outside both prescribed signs:",unchecked)


if __name__=="__main__":
    constants()
    pointwise()
    polynomials()
    pell()
    print("The finite checks do not prove the analytic estimates or a global match.")
