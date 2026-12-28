"""Integer support search. Use Python 3.10+ without -O."""
from math import isqrt
from itertools import combinations
from functools import lru_cache
from bisect import bisect_left, bisect_right
H0, CAP = 187, 28500
assert (CAP**39500).bit_length()-1 > 1319000-3928*H0
assert CAP < 2*3*5*7*11*13
primes = [n for n in range(2,CAP//6+2) if all(n%j for j in range(2,isqrt(n)+1))]
def pairs():
    for i,p in enumerate(primes):
        for q in primes[i+1:]:
            if p*q*min(6,q)>CAP:
                break
            a,b = [u for u in primes[:4] if u not in (p,q)][:2]
            P = max(30,p*q*min(q+1,a*b))
            if P<=CAP:
                yield (p,(q,)),P
    for p in primes:
        for i,q in enumerate(primes):
            if p*q*q>CAP:
                break
            if p==q:
                continue
            for r in primes[i+1:]:
                if p*(q*r)**2>CAP:
                    break
                if r==p:
                    continue
                other = min(u*v for u,v in combinations(primes[:25],2)
                            if p not in (u,v) and q not in (u,v) and r not in (u,v)
                            and u*v>=q*r)
                # If an omitted prime could improve the minimum, use q*r.
                if other > 2*(primes[24]+1):
                    other = q*r
                P = p*q*r*other
                if P<=CAP:
                    yield (p,(q,r)),P

@lru_cache(None)
def limits(P):
    log_floor = (P**1000).bit_length()-1
    T = 1319000 - (39500*log_floor)//1000
    if T < 3928*H0:
        return None
    R = (T-3928*H0+3699)//3700
    low = 27*H0//10 - R - 1
    high = (27*T+39279)//39280 + 1
    return R,low,high

@lru_cache(None)
def powers(p):
    data=[]
    x=p**11
    while x<1<<780:
        data.append(x)
        x*=p
    return data

def candidates(p,group,P):
    bounds=limits(P)
    if bounds is None:
        return
    R,low,high=bounds
    assert high<=780 and R<=106
    lo,hi=1<<low,1<<high
    xs=powers(p)
    ys=powers(group[0])
    zs=[1] if len(group)==1 else powers(group[1])
    shift=R+1
    for z in zs:
        if ys and ys[0]*z>hi:
            break
        for y in ys[bisect_left(ys,lo//z):bisect_right(ys,hi//z)]:
            B=y*z
            start=bisect_left(xs,max(lo,B>>shift))
            stop=bisect_right(xs,min(hi,B<<shift))
            if start<stop:
                yield B,xs,start,stop,R

def count():
    for k in (1,2):
        n=m=0
        for (p,g),prod in pairs():
            if len(g)!=k:
                continue
            n+=1
            m+=sum(b-a for _,_,a,b,_ in candidates(p,g,prod))
        print(k,n,m,flush=True)
if __name__=="__main__":
    count()
