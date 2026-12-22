"""Small independent comparisons for the odd endpoint proof. Do not use -O."""
from math import prod,isqrt
from itertools import product
from odd_candidates import generate
import verify_smaller as v

def divisors(n):
    P=list(v.distinct_factors(n))
    return [prod(z) for z in product(*[(1,p) for p in P])]

def brute(x):
    A=divisors(x);B=divisors(x+2)
    R=max(A)*max(B)
    for F,G in product(A,B):
        if all(isqrt(t)**2==t for t in (F*x,G*(x+2))):continue
        if F%8!=x%8 or G%8!=(x+2)%8:continue
        if not all(any((F*t*t+2)%q==0 for t in range(q)) for q in v.distinct_factors(x+2)):continue
        if not all(any((G*t*t-2)%q==0 for t in range(q)) for q in v.distinct_factors(x)):continue
        for q in (3,5,7,11,13,17,19):
            if x*(x+2)%q==0:continue
            u={F*t*t%q for t in range(1,q)}
            z={(G*t*t-2)%q for t in range(1,q)}
            if not u&z:break
        else:yield x,F,G,R

def reciprocity(x,y):
    # (-2 / (y+2)) * (2 / x) = (-1)^((x-1)(y+1)/4)
    a=y+2
    return ((a-1)//2+(a*a-1)//8+(x*x-1)//8-(x-1)*(a-1)//4)%2==0

if __name__=='__main__':
    tt=[(x,y) for x,y in product(range(1,8,2),repeat=2)
        if reciprocity(x,y) and reciprocity(y,x)]
    assert tt==[(1,1),(3,3),(5,5),(7,7)]
    print('Allowed modulo 8',tt)
    spf=v.sieve(20002)
    count=0
    for x in range(3,20000,2):
        s=set(brute(x))
        assert set(generate(x,spf))==s
        count+=len(s)
    print('Independent subset comparisons through 20000, candidates',count)
