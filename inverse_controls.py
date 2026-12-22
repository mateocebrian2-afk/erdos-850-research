"""Cross-check inverse generation by direct Pell recurrence and trial division."""
from itertools import combinations
from math import prod, isqrt
from inverse_supports import generate, centers, required
import quartic_squarefree as q


def strip(n,primes):
    S = []
    for p in primes:
        if n%p == 0:
            S.append(p)
            while n%p == 0:
                n //= p
    return tuple(S) if n==1 else None


def main():
    P = (2,3,5,7,11,13,17,19)
    A = tuple(p for p in range(2,98) if all(p%a for a in range(2,isqrt(p)+1)))
    actual = list(generate(P,A))
    direct = []
    count = 0
    for n in range(1,len(P)+1):
        for factors in combinations(P,n):
            d = prod(factors)
            T,_ = q.fundamental(d)
            prev,M = 1,T
            rows = []
            for k in range(1,25):
                count += 1
                R = strip(M,A)
                if R is not None:
                    rows.append((k,R,M))
                    L,H = strip(M-1,P),strip(M+1,P)
                    if None not in (L,H):
                        direct.append(((L,R,H),M-1,d,k))
                prev,M = M,2*T*M-prev
            assert rows == list(centers(d,A)),d
    assert actual == direct and len(actual)==97
    assert len({key for key,*_ in actual})==97
    print(count,"direct Pell powers across 255 d values matched all center and endpoint outputs")
    # Strip every prime seen previously, then check a new factor remains.
    for T in range(2,52):
        a,b = 1,T
        earlier = 1
        for k in range(1,61):
            from math import gcd
            z = b
            while (g:=gcd(z,earlier))>1:
                z//=g
            assert z>1,(T,k)
            earlier *= b
            a,b = b,2*T*b-a
    print("3000 first-occurrence checks passed")
    ranks = {p:q.rank_prime((2,1),3,p) for p in (2,13,181)}
    assert ranks=={2:1,13:3,181:5}
    assert required(15)-set(ranks.values())=={15}
    print("d=3, middle ranks",ranks,"missing rank 15")


if __name__=='__main__':
    main()
