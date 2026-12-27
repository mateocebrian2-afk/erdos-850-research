"""Reproduce the finite checks. No external files. Python 3 and SymPy."""
from fractions import Fraction
from math import gcd, isqrt, prod

import sympy as sp
from sympy.ntheory.modular import crt


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def trace(r, t):
    a, b = 2, t
    for _ in range(r):
        a, b = b, t*b-a
    return a


def symbolics():
    t = sp.Symbol("t")
    for q in list(sp.primerange(3, 60)):
        p = trace(q, sp.Poly(t, t))
        for k in (-1, 1):
            f = p + 6*k
            check(abs(f.discriminant()) == q**q * 32**((q-1)//2), q, k)
    print("Both signed trace discriminants for odd primes through 59: OK")
    for k in (-1, 1):
        c = (1-3*k)//2
        f = t**2-4*c
        check(sp.expand(trace(2,t)+6*k-f) == 0)
        check(sp.expand(16*sp.discriminant(t**3+sp.Symbol('T')*t**2+c*t,t)
                        .subs(sp.Symbol('T'),t) - 16*c*c*f) == 0)
        check(sp.resultant(f,t**2-3*c,t)==c**2)
        w = -k*t
        F = w**3-3*w-6
        A = w**2+6*w+1
        J = 3*w**3+3*w**2+9*w+17
        check(sp.expand(F+k*(trace(3,t)+6*k))==0)
        check(sp.expand(J**2-A**3-8*F**2)==0)
        check(sp.resultant(F,A,t)==1024)
        check(sp.expand(-16*(4*(-3*A)**3+27*(2*J)**2)+2**9*3**3*F**2)==0)
    print("Quadratic and cubic curve identities and coprimality resultants: OK")
    z, b, K = sp.symbols("z b K", positive=True)
    opt = b*(K+b)/(K+2*b)
    cost = K*(1-z)**2 + b*(1+(2*z-1)**2)/2
    check(sp.simplify(cost-opt-(K+2*b)*(z-(K+b)/(K+2*b))**2) == 0)
    check(sp.simplify(opt.diff(K)-b**2/(K+2*b)**2)==0)
    Q = sp.Rational
    for v, expected in [(Q(3,8),[Q(11,112),Q(23,232),Q(25,248)]),
                        (Q(3,5),[Q(8,55),Q(17,115),Q(19,125)])]:
        row = [opt.subs({b:v,K:1+v*(c-Q(1,2))})/3 for c in [Q(1,2),Q(2,3),1]]
        check(row == expected and row[0]<row[1]<row[2])
        print("b =", v, "baseline, eta=1/4, eta=0:", *row)
    print("Coefficients from the two degree estimates:", 1/Q(11,3), 1/Q(8,3))


def primitive(t):
    # Every trace of a smaller positive unit is an integer >=3.
    for j in range(2, t.bit_length()+1):
        if trace(j,3)>t:
            break
        lo, hi = 3, isqrt(t+2)
        while lo<=hi:
            mid=(lo+hi)//2
            val=trace(j,mid)
            if val==t:
                return False
            if val<t:
                lo=mid+1
            else:
                hi=mid-1
    return True


def vp(x,p):
    x=abs(x)
    check(x>0)
    v=0
    while x%p==0:
        x//=p
        v+=1
    return v


def square_root(x):
    v=isqrt(x)
    check(v*v==x)
    return v


def crt_pair(congruences):
    a, m=crt([b for b,_ in congruences],[v for _,v in congruences])
    return int(a), int(m)


def local(r,k):
    i,j=(-1,0) if k==1 else (0,1)
    signs=[p for p in sp.primerange(5,60) if r%p][:4]
    drops=[(p,i if index<2 else j,index+2) for index,p in enumerate(signs)]
    A=[(p*p,p-(h-i)) for p,h,_ in drops]
    extra=[2,3,41,43]
    third=[]
    # Require both directions of multiplicity change at the remaining shift.
    for p in sp.primerange(13,5000):
        if p in signs+extra or r%p==0:
            continue
        def value(a):
            return (trace(r,4*a+2)+6*k)//4
        a0=next((v for v in range(p) if value(v)%p==0),None)
        if a0 is None:
            continue
        upper, lower=(1,3) if not third else (3,1)
        for exponent in range(1,upper):
            a0=next(a0+l*p**exponent for l in range(p)
                    if value(a0+l*p**exponent)%p**(exponent+1)==0)
        if value(a0)%p**(upper+1)==0:
            a0+=p**upper
        A.append((p**(upper+1),a0))
        third.append((p,upper,lower))
        if len(third)==2:
            break
    check(len(third)==2)
    a,period=crt_pair(A)
    B=[(p**(e+1),p**e-h) for p,h,e in drops]
    B+=[(p**(e+1),p**e-k) for p,_,e in third]
    B0=prod(b for b,_ in B)*prod(extra)
    # Choose a large enough for a solution in the requested interval.
    if r==1:
        a+=period*(4*B0//period+1)
    while True:
        t=4*a+2
        M=(trace(r,t)+2*k)//4
        if M>2*B0 and all(isqrt(v)**2!=v for v in [a,a+1]) and primitive(t):
            break
        a+=period
    B+=[(p,M) for p in extra]
    n0,Nstep=crt_pair(B)
    N=n0+((M-1-n0)//Nstep)*Nstep
    check(3<=N<M<2*N and trace(r,t)==4*(M+k)-6*k)
    for p in signs+extra+[v[0] for v in third]:
        for h in [-1,0,1]:
            check(((N+h)%p==0)==((M+h)%p==0))
    for p,up,lo in third:
        check(vp(M+k,p)==up and vp(N+k,p)==lo)
    for p,h,e in drops:
        check(vp(N+h,p)==e and vp(M+h,p)==1)
    u=square_root((M+i)//a)
    v=square_root((M+j)//(a+1))
    check(a*u*u==M+i and (a+1)*v*v==M+j)
    for p in sp.primerange(2, min(sp.factorint(r)) if r>1 else 100):
        check((u*v)%p!=0)
    D=prod(p for z in [a,a+1] for p,e in sp.factorint(z).items() if e%2)
    Wf=4*square_root(a*(a+1)//D)
    Wr=Wf*u*v
    check(t*t-4==D*Wf*Wf and trace(r,t)**2-4==D*Wr*Wr)
    delta=M-N
    gs={h:gcd(M+h,N+h) for h in [-1,0,1]}
    T=Fraction(2*delta,prod(gs.values()))
    c=prod(gs[h]//gcd(gs[h],(M+h)//gs[h]) for h in [i,j])
    Z=prod((M+h)//gcd(M+h,(N+h)**2) for h in [i,j])
    K0=square_root(Z*c//D)
    check(K0*K0*D==Z*c)
    R=Fraction(delta**2,(M+i)*(M+j))
    Q=Z*(1-R)
    check(Q.denominator==1)
    for p,h,e in drops:
        sign=1 if h==i else -1
        rhs=2*sign*T*gs[k]*K0
        check(rhs.denominator%p!=0)
        check(vp((Q*Wr-rhs).numerator,p)==e-1)
        check((r*Z*Wf-rhs).numerator%p==0)
    print(f"Local only: r={r:2}, k={k:2}, bits(M)={M.bit_length():4}, "
          f"sign primes={signs}, third primes={[p for p,_,_ in third]}: OK")


if __name__ == "__main__":
    symbolics()
    for r in [1,3,5,7,11,15,35]:
        for k in [-1,1]:
            local(r,k)
    print("No global matching claim. Analytic estimates require mathematical review.")
