"""Reproduce the two modular certificates. Compile as in INTERPOLATION.md."""
from fractions import Fraction
from concurrent.futures import ThreadPoolExecutor
from subprocess import check_output
from math import factorial
import sys

assert __debug__
# Each entry gives the right endpoint and the power d on that interval.
segments = {
    15: [('1/2',2), ('2/3',2), ('1',2)],
    24: [('7/16',7), ('9/16',7), ('16/25',9), ('13/19',10),
         ('18/25',11), ('19/25',13), ('19/24',14), ('23/28',15),
         ('17/20',16), ('23/26',18), ('29/32',17), ('27/29',18),
         ('21/22',18), ('41/42',18), ('1',21)]
}

def tests(k):
    lo = (0,1)
    for endpoint,d in segments[k]:
        f = Fraction(endpoint)
        hi = (f.numerator, f.denominator)
        assert Fraction(*lo) < f <= 1
        yield (k,d,*lo,*hi)
        yield (k,d,*hi[::-1],*lo[::-1])
        lo = hi
    assert lo == (1,1)

def expected(args):
    k,d,a,b,c,e = args
    l = [(i,j) for i in range(15*d) for j in range(15*d)
         if b*(i-3*d)+a*(j-3*d)<0 and e*(i-3*d)+c*(j-3*d)<0]
    I,J = map(max,zip(*l))
    R = sum(x+(x+1)//2 for x in ((k-1)*i for i in range(1,d+1)))
    C = len(l)
    assert C>R and max(I,J)<=125 and (k-1)*d<600
    row = f'{k} {d} {a}/{b} {c}/{e} {I} {J} {R}x{C} rank {R} degree {J} gcd 0'
    # Strict powers of 2 bounding factorials and C give simple uniform bounds.
    E = C.bit_length()+factorial(R).bit_length()+(2*I+4*J)*R
    q = max(b,e)
    bound = max(factorial(2*J).bit_length()+2*J*E, q*((k+2)*d+E))
    assert J >= d
    return row, (bound, q*(J-d), q*d)

def run(args):
    row, bounds = expected(args)
    for exe in ('interpolation','interpolation_direct'):
        actual=check_output(['./'+exe, *map(str,args)], text=True).strip()
        assert actual==row, (exe,args,actual,row)
    return row,bounds

def report(check,workers):
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for k in segments:
            jobs=list(tests(k))
            results=list(pool.map(check,jobs))
            print(f'k={k} | {len(jobs)} intervals | primes 1009, 1013')
            for row,_ in results:
                print(row)
            E,A,B=map(max,zip(*(bounds for _,bounds in results)))
            assert A>=13 and B>=1
            print(f'Uniform upper bound for m^2: 2^{E} b^{A} N_{k}^{B}',flush=True)

if __name__ == '__main__':
    report(run, int(sys.argv[1]) if len(sys.argv)>1 else 1)
