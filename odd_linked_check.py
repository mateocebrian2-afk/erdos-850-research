from itertools import product
from math import prod
import odd_linked as l
import odd_candidates as baseline
import verify_smaller as v
import support_residue_sieve as old
import linked_exponent_sieve as link

spf=v.sieve(20002)
for x in range(3,2000,2):
    S=(v.support(x,spf),v.support(x+2,spf))
    F=(prod(v.sf(x,spf)),prod(v.sf(x+2,spf)))
    assert l.inspect(x,S,F,spf)=="remain",x
print('Realized odd pairs retained:',999)
# Find a linked-two exclusion, then verify directly by enumerating exponent
# difference residues modulo the largest needed power of two.
for x in range(3,20001,2):
    S=(v.support(x,spf),v.support(x+2,spf))
    for _,F,G,R in baseline.generate(x,spf):
        witness=[]
        f=(F,G)
        if l.inspect(x,S,f,spf,witness=witness)!="linked_two":continue
        q,r=witness
        masks=old.masks(S,f)
        data=[]
        too_large=False
        for i,s in enumerate(S):
            w=tuple(int((f[i]%p==0)!=(p in v.sf(x+2*i,spf))) for p in s)
            h=max(link.exponent(p) for p in S[1-i]+(q,r))
            if (1<<h)**len(s)>1000000:
                too_large=True;break
            def char(a,p): # compute exponent of 2-primary part by direct powers
                k=link.exponent(p);m=1<<k
                g=next(t for t in range(2,p) if pow(t,(p-1)//2,p)==p-1)
                root=pow(g,(p-1)//m,p)
                return next(e for e in range(m) if pow(root,e,p)==pow(a,(p-1)//m,p))
            vals=set()
            P=S[1-i]
            def evaluate(z,p):
                return prod(pow(b,e,p) for b,e in zip(s,z))%p
            for u in product(range(1<<h),repeat=len(s)):
                z=tuple(a+2*b for a,b in zip(w,u))
                if any(pow(evaluate(z,p),(p-1)//(1<<link.exponent(p)),p)!=1 for p in P):continue
                vals.add(tuple(char(evaluate(z,p),p) for p in (q,r)))
            data.append(vals)
        if too_large:continue
        def at(p):
            tot=[]
            for t in range(1,p):
                if (t+2)%p==0:continue
                if t not in old.coordinate_residues(S[0],masks[0],p) or (t+2)%p not in old.coordinate_residues(S[1],masks[1],p):continue
                tot.append((char(t*pow(x,-1,p)%p,p),char((t+2)*pow(x+2,-1,p)%p,p)))
            return set(tot)
        Q=at(q);R=at(r)
        for k,T in enumerate((Q,R)):
            assert any(all(t[i] in {a[k] for a in data[i]} for i in range(2)) for t in T)
        assert not any((a[0],b[0]) in Q and (a[1],b[1]) in R for a,b in product(*data))
        print('Direct joint witness',x,f,'supports',S,'external primes',q,r)
        print('Coordinate character pair images:',*[sorted(z) for z in data])
        print('Allowed pairs at the two primes:',sorted(Q),sorted(R))
        raise SystemExit(0)
raise AssertionError('No witness with manageable direct search')
