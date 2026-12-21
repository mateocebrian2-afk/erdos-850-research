"""Finite mixed exponent tests on the linked sieve survivors, Erdos #850."""
from collections import Counter
from itertools import product
from math import gcd, prod
import verify_smaller as v
import linked_exponent_sieve as l
import support_residue_sieve as s

PERIODS = (4, 8, 12, 14, 20, 22)
PRIMES = sorted(set(l.EXTERNAL) | {7,19,23,31,43,67,71,89,127,199,211,281,331,353,397,419,463})
LIMIT = 500000


def representatives(S, F, i, E):
    # Positive exponent representatives, including E for residue zero.
    checks = [(q, (q-1)//gcd(E,q-1), i-j)
              for j in range(3) if i != j for q in S[j] if q != 2]
    choices = [range(1 if F[i]%p == 0 else 2, E+1, 2) for p in S[i]]
    for exps in product(*choices):
        z = prod(p**a for p,a in zip(S[i],exps))
        if all(pow(z,h,q) == pow(b,h,q) for q,h,b in checks):
            yield z


def trial(S,F,E):
    if any((E//2)**len(sp)>LIMIT for sp in S):
        return None
    opts = [list(representatives(S,F,i,E)) for i in range(3)]
    if not all(opts):
        return ()
    if prod(map(len,opts))>LIMIT:
        return None
    live = list(product(*(range(len(o)) for o in opts)))
    union = set().union(*S)
    used = []
    for q in sorted(PRIMES,key=lambda p:(-gcd(E,p-1),p)):
        if q in union:continue
        h = (q-1)//gcd(E,q-1)
        patterns = {tuple(pow(r+i,h,q) for i in range(3)) for r in range(1,q-2)}
        labels = [[pow(z,h,q) for z in o] for o in opts]
        new = [(a,b,c) for a,b,c in live
               if (labels[0][a],labels[1][b],labels[2][c]) in patterns]
        if len(new)<len(live):used.append(q)
        live = new
        if not live:return tuple(used)
    return None


def run():
    assert all(all(q%p for p in range(2,q)) for q in PRIMES)
    spf = v.sieve(100002)
    counts = Counter()
    starts = set()
    for x in range(1,100001):
        S = tuple(v.support(x+i,spf) for i in range(3))
        if min(map(len,S))<2:continue
        for F in v.candidates(x,S,spf):
            if s.first_failure(S,F) or l.first_failure(x,S,F,spf):continue
            starts.add(x)
            for E in PERIODS:
                witness = trial(S,F,E)
                if witness is not None:
                    print(x,*F,E,*witness,flush=True)
                    counts[E]+=1
                    break
            else:
                print('unresolved',x,F,flush=True)
                counts[0]+=1
    print('summary',len(starts),sum(counts.values()),sorted(counts.items()))
    assert len(starts)==186 and sum(counts.values())==213 and not counts[0]


if __name__ == '__main__':
    run()
