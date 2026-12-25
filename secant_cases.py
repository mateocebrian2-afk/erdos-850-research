"""Reconcile the five sieve logs with the four cases of EQUALITY_BOUND.md."""
from pathlib import Path
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions")


def lines(name):
    return Path(__file__).with_name(name+'.log').read_text().splitlines()


def power_limit(a, exponent):
    # First integer with its a-th power at least 2^exponent.
    bound=1<<exponent
    lo,hi=0,1<<((exponent+a-1)//a)
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**a<bound:
            lo=mid
        else:
            hi=mid
    return hi


def check(code,a,b,M,K,start,stop,cap):
    end=power_limit(a,cap)
    rows=lines('secant'+str(code))[1:]
    assert len(rows)==stop-start
    points=checks=near=0
    for s,line in enumerate(rows,start):
        i,j,bin_id,k,T,count,visits,exact,close,hits=map(int,line.split())
        assert (i,j,bin_id)==(a,b,s)
        assert k==0 and T==32768 if a==38 else 6<=k<=15 and 8<=T<=4096
        X=1<<s
        # The number of positive integers 1 mod M in this half-open bin.
        upper=min(2*X,end)
        size=(upper-2)//M-(X-2)//M
        assert size>0 and count==(size+(1<<k)-1)>>k
        assert visits>=exact>=close>=hits==0
        points+=size
        checks+=exact
        near+=close
    assert (1<<(stop-1))<end<=1<<stop
    cases=lines('near'+str(code)) if near else []
    assert len(cases)==near
    for record in cases:
        i,j,p,q,r,t=map(int,record.split())
        assert (i,j)==(a,b) and (1<<start)<=p<end and p%M==q%K==1
        R,U=p**a,q**b
        assert abs(R-U)<<96<R
        assert (R-1)%q==r and (U-1)%p==t and r and t
    print(a,b,M,K,start,stop,points,checks,near,0)


if __name__=='__main__':
    initial=[s.split() for s in lines('equality_cases')[-4:]]
    assert initial==[s.split() for s in (
        '23 15 3 2 15/2 782 1332','23 22 3 3 22/3 782 1044',
        '30 23 4 3 15/2 1080 1332','38 23 5 3 38/5 1368 1891')]
    # For each possible residue of an odd base, test the necessary modulus.
    for degree,steps in [(15,[6,10]),(22,[22]),(23,[46]),(38,[38])]:
        for residue in range(1,2*degree,2):
            if gcd(degree,residue-1)>2:
                assert any((residue-1)%m==0 for m in steps)
    print('a b M K start stop inputs exact close hits')
    check(23,23,22,22,46,34,46,1044)
    check(30,30,23,46,2,36,45,1332)
    check(38,38,23,46,38,36,42,1596)
    check(6,23,15,6,46,34,40,920)
    check(10,23,15,10,46,34,40,920)
    print('remaining after the polynomial check at 1596 bits')
    print('a b v w inclusive_lower_log2P exclusive_upper_log2P')
    print('23 15 3 2 920 1332')
