"""Direct modular powers, independent of discrete logs and affine solver.

Verifies a strict three-prime obstruction at x=5760 and F=(6,5761,2).
Also reports the matching one- and two-prime projections.
"""
from itertools import product, combinations
from math import prod

S=((2,3,5),(7,823),(2,43,67))
F=(6,5761,2)
Q=(17,193,97)

def two_part(n):
    return n&-n

def char(r,q):
    return pow(r%q,(q-1)//two_part(q-1),q)

def exact_residues(i,q):
    # q avoids supports; the exponent period divides q-1, which is even.
    return {prod(t)%q for t in product(*[
        {pow(p,e,q) for e in range(1,q) if e%2==int(F[i]%p==0)}
        for p in S[i]])}

def check(Q):
    support=tuple(sorted(set().union(*S)-{2}))
    mod=max(two_part(q-1) for q in support+Q)
    signatures=[]
    for i in range(3):
        others=[(j,q) for j in range(3) if j!=i for q in S[j] if q!=2]
        primes=tuple(q for j,q in others)+Q
        C=[tuple(tuple(char(pow(p,e,q),q) for q in primes)
                 for e in range(int(F[i]%p==0),mod,2)) for p in S[i]]
        expected=tuple(char(i-j,q) for j,q in others)
        A=set()
        for row in product(*C):
            t=tuple(prod(a)%q for a,q in zip(zip(*row),primes))
            if t[:len(others)]==expected:A.add(t[len(others):])
        signatures.append(A)
    choices=[]
    for q in Q:
        a,b,c=(exact_residues(i,q) for i in range(3))
        choices.append(sorted({tuple(char(t+i,q) for i in range(3))
                              for t in a if (t+1)%q in b and (t+2)%q in c}))
    count=sum(all(tuple(row[i] for row in t) in signatures[i] for i in range(3))
              for t in product(*choices))
    print("moduli",Q,"period",mod,"signature sizes",tuple(map(len,signatures)),
          "target sizes",tuple(map(len,choices)),"compatible",count,flush=True)
    return count

if __name__=="__main__":
    for n in (1,2,3):
        for qs in combinations(Q,n):
            assert bool(check(qs))==(n<3)
    print("Strict three-prime obstruction confirmed using modular powers only.")
