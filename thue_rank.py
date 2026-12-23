"""Odd power uniqueness compared with the earlier 2-primary test."""
from audit_thue import verify
from collections import Counter
from functools import lru_cache
from itertools import product
from legendre_rank_check import sieve, support, lifted_matrices, dims

if not __debug__:
    raise RuntimeError("Enable assertions")


@lru_cache(None)
def character(q, r):
    # Return the r roots of unity, indexed by exponents of a generator.
    assert (q-1) % r == 0
    for a in range(2, q):
        u = pow(a, (q-1)//r, q)
        if u != 1:
            return {pow(u, i, q): i for i in range(r)}
    raise AssertionError


def rows_for(S, i, r):
    for j in range(3):
        if i == j:
            continue
        for q in S[j]:
            if (q-1) % r == 0:
                table = character(q, r)
                yield [table[pow(p, (q-1)//r, q)] for p in S[i]]


def rank(rows, r):
    basis = {}
    for row in rows:
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i not in basis:
                basis[i] = [(x*pow(a, -1, r)) % r for x in row]
                break
            row = [(x-a*y) % r for x,y in zip(row, basis[i])]
    return len(basis)


def dimensions(S, r):
    return tuple(len(S[i])-rank(rows_for(S, i, r), r) for i in range(3))


def quadratic(S):
    return dims(S, None, True, lifted_matrices(S))


def direct(S, i, r):
    # No character tables or elimination. Test all residues of the exponents.
    primes = [q for j in range(3) if j != i for q in S[j] if (q-1)%r == 0]
    count = 0
    for exps in product(range(r), repeat=len(S[i])):
        value = 1
        for p,a in zip(S[i], exps):
            value *= p**a
        if all(pow(value, (q-1)//r, q) == 1 for q in primes):
            count += 1
    return count



@lru_cache(None)
def allowed(q,r):
    ch = character(q,r)
    return {(ch[pow(x,(q-1)//r,q)],ch[pow(x+1,(q-1)//r,q)],ch[pow(x+2,(q-1)//r,q)]) for x in range(1,q-2)}

@lru_cache(None)
def values(s, constraints, r):
    ans = []
    for exps in product(range(r),repeat=len(s)):
        if all(sum(a*b for a,b in zip(row,exps))%r==0 for row in constraints):
            val=1
            for p,e in zip(s,exps): val*=p**e
            ans.append(val)
    return ans


def shift_test(x, S, r, V, triples):
    # At a unit position j, the ratio differs from v by an r-th power.
    # If r divides the gap this determines the ratio mod r^2.
    m = r*r
    for i in range(3):
        if r not in S[i]:
            continue
        j,k = (i+1)%3, (i+2)%3
        def gaps(j):
            return {v:(x+j)*(pow(v,1-r,m)-1)%m for v in V[j]}
        a,b = gaps(j), gaps(k)
        def val(n):
            e=0
            while n%r==0:
                e+=1
                n//=r
            return e
        c = {v:(val(x+i)+val(v))%r for v in V[i]}
        assert a[1] == b[1] == 0
        return [t for t in triples if a[t[j]] == b[t[k]]
                and ((x+i+a[t[j]])%m == 0 or c[t[i]] == 1)]

    # No position divisible by r. Use the quotient of units by r-th powers.
    def code(v):
        return pow(v,r-1,m)
    possible={tuple(code(y+i) for i in range(3)) for y in range(m)
              if all((y+i)%r for i in range(3))}
    maps=[{v:code((x+i)*v) for v in V[i]} for i in range(3)]
    assert tuple(row[1] for row in maps) in possible
    return [t for t in triples if tuple(row[v] for row,v in zip(maps,t)) in possible]


def eliminates(x,S,r,qs,d):
    if r**sum(d)>3000:
        return None
    V = [values(S[i],tuple(tuple(a) for a in rows_for(S,i,r)),r) for i in range(3)]
    assert [len(v) for v in V] == [r**n for n in d]
    triples = [t for t in product(*V) if t.count(1)<2]
    triples = shift_test(x,S,r,V,triples)
    if not triples:
        return r*r
    for q in qs:
        if any(q in s for s in S):
            continue
        masks=allowed(q,r)
        if len(masks)==r**3:
            continue
        ch=character(q,r)
        a,b,c=[{v:ch[pow((x+i)*v,(q-1)//r,q)] for v in V[i]} for i in range(3)]
        assert (a[1],b[1],c[1]) in masks
        triples=[t for t in triples if (a[t[0]],b[t[1]],c[t[2]]) in masks]
        if not triples:
            return q
    return None


degrees=(3,5,7,11,13)
spf200=sieve(200)
tests={r:[q for q in range(r+1, 200, r) if spf200[q]==q] for r in degrees[:3]}


def classify(x,S):
    if not min(quadratic(S)):
        return 'quadratic',2,0
    ds = {r:dimensions(S,r) for r in degrees}
    for r,d in ds.items():
        if d.count(0)>=2:
            return 'rank',r,0
    for r,qs in tests.items():
        last=eliminates(x,S,r,qs,ds[r])
        if last:
            return 'shift' if last==r*r else 'external',r,last
    return 'open',0,0


def run(n):
    spf = sieve(n+2)
    counts, examples = Counter(), {}
    for x in range(1,n+1):
        S=tuple(support(x+i,spf) for i in range(3))
        if min(map(len,S))<2:
            continue
        label,r,last=classify(x,S)
        counts[label,r]+=1
        if r>2:
            verify(x,S,r,last)
        if r>2 and (label,r) not in examples:
            d=dimensions(S,r)
            assert all(direct(S,i,r)==r**d[i] for i in range(3))
            examples[label,r]=(x,S,d,last)
    print('limit',n,'eligible',sum(counts.values()))
    for key in sorted(counts):
        print(*key,counts[key],*([examples[key]] if key in examples else []))
    print('additional',sum(v for (label,r),v in counts.items() if r>2))


def large_examples():
    for x, S in [
        (10000000000000000000248, ((2, 3, 7, 43, 1255129, 1102894316113), (37, 79, 281, 757, 2810881, 5721719), (2, 5, 922367, 43366685928703))),
        (10000000000000000000770, ((2, 3, 5, 6659, 146893, 340775708857), (18773, 5206391, 102312698497), (2, 127, 439, 937, 4801, 9967826513))),
        (10000000000000000005319, ((338341, 14991901, 1971463159), (2, 5, 151, 271, 60686147, 100670959), (3, 443, 665131, 1289839, 8770661))),
    ]:
        label,r,last=classify(x,S)
        assert r>2
        verify(x,S,r,last)
        print(x,S,label,r,last,quadratic(S),dimensions(S,r))


if __name__ == '__main__':
    run(100000)
    large_examples()
