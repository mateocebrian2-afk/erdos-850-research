"""Audit the two finite ranges in REMAINDER_BOUNDS.md using integers."""
from bisect import bisect_left, bisect_right
from math import isqrt


def root(n,k):
    if k==4:
        return isqrt(isqrt(n))
    low, high = 1, 1 << ((n.bit_length()+k-1)//k)
    while high-low>1:
        mid=(low+high)//2
        if mid**k<=n:
            low=mid
        else:
            high=mid
    assert low**k<=n<high**k
    return low


def primes(maximum):
    sieve=bytearray([1])*(maximum+1)
    for p in range(3,isqrt(maximum)+1,2):
        if sieve[p]:
            sieve[p*p::2*p]=bytes((maximum-p*p)//(2*p)+1)
    return (p for p in range(3,maximum+1,2) if sieve[p])


def rows(mode,limit):
    if mode=='two':
        for a in range(4,limit.bit_length()-1):
            yield 1<<a, 1<<((19*a+83)//84)
        return
    minimum=22 if mode=='small' else 53
    for p in primes(root(limit-1,minimum)):
        v=5 if mode=='small' else 12
        Q=p**v
        while Q**4 < limit:
            lower,upper=(9*v//25+1,2*v//5) if mode=='small' else (2*v//5+1,8*v//19)
            for d in range(lower,upper+1):
                R=Q**4*p**d
                if R>=limit:
                    break
                yield R,Q
            Q*=p
            v+=1


def options(R,Q,limit,table,degrees):
    margin=4*R//Q if Q>=4 else 2*R
    lo,hi=max(16,R-margin),min(R+margin,limit-1)
    # When U=t^4 at zero excess, X_i >= t >= floor(lo^(1/4)).
    narrow=2*(R-1)//root(lo,4)
    for t in range(root(max(lo,R-narrow)-1,4)+1,root(min(hi,R+narrow),4)+1):
        yield t**4
    yield from table[bisect_left(table,lo):bisect_right(table,hi)]
    for b in degrees:
        if b>=hi.bit_length():
            break
        t=root(hi,b)
        while t>=2 and t**b>=lo:
            yield t**b
            t-=1


def verify(mode,bits):
    limit=1<<bits
    # Tabulate all integer powers of degrees >=cut in the chosen range.
    cut={'small':22,'large':53,'two':64}[mode]
    powers=[]
    for t in range(2,root(limit-1,cut)+1):
        z=t**cut
        while z<limit:
            powers.append(z)
            z*=t
    powers.sort()
    # Exact possible degrees below cut for positive excess.
    degrees=sorted({4*w+f for w in range(1,cut) for f in range(1,8*w//19+1)
                    if 4*w+f<cut})
    count=tests=exact=0
    for R,Q in rows(mode,limit):
        count+=1
        for U in options(R,Q,limit,powers,degrees):
            if R==U:
                continue
            tests+=1
            if 2*(U-1)%abs(U-R)==0:
                print('unresolved',R,Q,U)
                exact+=1
    print(mode,'table',len(powers),'rows',count,'tests',tests,'exact divisions',exact)
    if exact:
        raise ArithmeticError('unresolved pair')


if __name__=='__main__':
    verify('two',1154)
    verify('small',415)
    verify('large',902)
