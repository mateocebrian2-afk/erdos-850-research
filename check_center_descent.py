"""Exact checks for CENTER_DESCENT.md. Requires Python 3 and SymPy."""
from fractions import Fraction as Q
from sympy import symbols, cancel

if not __debug__:
    raise RuntimeError("Enable assertions")


def identities():
    a,b,g = symbols("a b g")
    A,c,h = a*g,b*g,g/b**3
    k = 2*(c-1)**3/(A-1)
    L = (k-2)/g
    d = (2*a-6*b-L)/g
    E = 4*b**3-d*L
    e = 2*(a-b)**3/(A-1)
    q = A**2/c**3
    J = (1-b/a)**3*A/(A-1)
    tests = [
        k*a - (2*b**3*g**2-6*b**2*g+6*b+L),
        d*(A-1)-2*(a**2-3*a*b+3*b**2-b**3*g),
        e-2*b**3-a*d,
        E*k-(L+2*b)**3,
        (h*L*E-8)*b**3-12*b**2*L-6*b*L**2-L**3+2*E,
        q-(a/b)**3/A,
        d*A/(2*g*b**3) - (J*q-1),
        h*q - a**2/b**6,
        h/q - g**2/a**2,
    ]
    for j,value in enumerate(tests):
        assert cancel(value)==0,j
    print(len(tests),"symbolic identities OK")


def small_L():
    assert Q(15,2)**18<2**53 and Q(15,2)**2>56
    R = Q(1,4)+Q(3,1)/Q(15,2)+Q(12,1)/Q(15,2)**2
    assert R==Q(259,300) and R+Q(8,60)<1 and R+8<9
    assert 60**2<16**3 and Q(56-16,2)==20
    assert (2+Q(16,20))**3<22 and (2+Q(1,15))**3<9
    count = 0
    for L in range(1,60):
        for E in range(1,9):
            for h in range(1,22):
                if not 9<=h*L*E<=21:
                    continue
                for b in range(21,15*L):
                    count += 1
                    assert E*(2+L*b**3*h)!=(L+2*b)**3,(L,E,h,b)
    print(count,"small-parameter tuples checked, 0 equalities")
    assert 11**15<2**52 and 11**3>2*665
    assert Q(7,10)**2+Q(42,110)+Q(12,121)+Q(8,665)<1
    print("Both lower bounds for L verified numerically at the rational cutoffs")


def bounds():
    # The upper exponent is 29/15 + (8/405) log_2(20/7).
    r = (Q(1964,1000)-Q(29,15))*405/8
    assert Q(20,7)**r.denominator<2**r.numerator
    # The positive branch has b>N^(1/15)/(sqrt(2)*(20/7)^(8/15)).
    assert 2**54>2**15*Q(20,7)**16
    assert (Q(3,2)**2 * 2**27)**2 > (2*6**2)**9
    for bound,lo,hi in [(Q(1,2),Q(61,100),Q(41,25)),(1,Q(39,100),Q(13,5))]:
        assert lo*2**54>40000**3
        assert (1-Q(1,40000))**3>Q(9999,10000)
        assert (1-lo*Q(9999,10000))**2<bound**2*lo
        assert (hi-1)**2<bound**2*hi
    print("Height exponents, denominator bounds and both forbidden intervals OK")


if __name__=="__main__":
    identities()
    small_L()
    bounds()
