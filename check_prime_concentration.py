"""Finite consistency checks for PRIME_CONCENTRATION.md. Python 3 and SymPy."""
from fractions import Fraction as Q
from math import comb
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions")


def identities():
    n,m,b,z=sp.symbols('N M b Z')
    a=b*m/n
    h=n**3/(m*b**4)
    e=2*(a-b)**3/(n**2-1)
    d=(e-2*b**3)/a
    den=n*m**3*(n**2-1)**2
    num=4*((m-n)**3-n**3*(n**2-1))**2
    assert sp.cancel(d**2*h-num/den)==0
    F=sp.Poly(z*den-num,n,m)
    assert F.total_degree()==10 and F.coeff_monomial(n**10)==-4
    fs=[(n-1)**4,(n+1)**4,(m-1)**3/(n-1),(m+1)**3/(n+1),
        (n**3/m)**3,m**3/n]
    assert sp.cancel(sp.prod(fs)-n**8*(n**2-1)**3*(m**2-1)**3)==0
    common=n*m**3*(n**2-1)
    degrees=[sp.Poly(sp.cancel(common*f),n,m).total_degree() for f in [1]+fs]
    assert max(degrees)==12
    j=sp.symbols('j')
    assert sp.expand((12*j+2)*(12*j+1)/2-(12*j-8)*(12*j-9)/2)==120*j-35
    print('Identities OK. Cleared degrees:',degrees)


def local():
    e=c=two=0
    for s in range(1,151):
        for r in range(1,3*s+1):
            w=3*min(r,s)-r
            assert min(4*r,3*s-r)<=2*w
            for L in (Q(1),Q(3),Q(9,2),Q(8),Q(31,3)):
                assert 3*s-r<=((3*L-1)/2)*w+3*max(0,s-L*r)
            e+=1
            if s<=3*r:
                u=4*min(r,s)-r-s
                assert min(3*(3*r-s),3*s-r)<=3*u
                c+=1
    for r in range(1,4):
        for v in range(1,201):
            for t in range(1,3*v+1):
                if min(r,t)!=1:
                    continue
                vals=[4*r,3-r,4*t,3*v-t]
                assert sum(vals)-max(vals)<=12+2*(3*min(r,1)-r+3*min(t,v)-t)
                two+=1
    print('Endpoint, center and overlapping 2-adic tests:',e,c,two)


def constants():
    # log 2 > 2*(1/3 + 1/(3*27) + 1/(5*243)) > 0.692, from the atanh series.
    assert 2*(Q(1,3)+Q(1,81)+Q(1,1215))>Q(692,1000)
    assert Q(3000)/Q(692,1000)**2<6300
    assert 3**10<2**27 and 10/Q(692,1000)<15
    assert Q(2434,100)*21**2<Q(9,10)*12000
    assert 15*12000 < 2**20  # e^20 > 2^20
    assert 5/Q(692,1000)<8
    # log 3 < 6/5 and e < 3.
    assert sum(Q(6,5)**k/sp.factorial(k) for k in range(5))>3
    assert Q(6,5)<2*Q(9,10)
    # Check the elementary inversion inequality with log(6T) < 6T-1.
    T=sp.symbols('T')
    assert sp.expand(36*T**2-3-6*T*(6*T-1))==6*T-3
    for m in range(1,500):
        assert comb(12*m+2,2)-comb(12*m-8,2)==120*m-35
    print('Logarithmic constants and dimension estimates OK')


if __name__=='__main__':
    identities()
    local()
    constants()
