"""Odd gap-two sieve using Luis Cebrian Fraile's exact/linked residue methods.

Run Python on Linux without -O. A local pass alone is not a height proof.
"""
from collections import Counter
from itertools import product,combinations
from math import prod
import argparse
import multiprocessing as mp
import verify_smaller as v
import odd_candidates as base
import support_residue_sieve as old
import linked_exponent_sieve as link

# Ordered endpoints at offsets 0 and 2, both odd, with disjoint supports.
MODS=old.PRIMES+old.POWERS+old.JOINT
EXTERNAL=link.EXTERNAL

def residue_possible(S,masks,m):
    a,b=(old.coordinate_residues(s,mask,m) for s,mask in zip(S,masks))
    return any((r+2)%m in b for r in a)

def inspect(x,S,F,spf,extended=True,witness=None):
    masks=old.masks(S,F)
    if not all(residue_possible(S,masks,m) for m in MODS):
        return "exact"
    xmask=old.masks(S,(prod(v.sf(x,spf)),prod(v.sf(x+2,spf))))
    W=tuple(tuple(((a^b)>>j)&1 for j in range(len(s))) for a,b,s in zip(xmask,masks,S))
    rows=link.system(S,W) # generic: supports at distinct offsets
    if not all(link.feasible(r) for r in rows):
        return "support_joint"
    choices=[]
    for q in EXTERNAL:
        if q in S[0] or q in S[1]:continue
        targets=[link.projected_logs(s,w,r,q) for s,w,r in zip(S,W,rows)]
        allowed=[]
        for i,s in enumerate(S):
            inv=pow((x+2*i)%q,-1,q)
            allowed.append({t for t in old.coordinate_residues(s,masks[i],q)
                            if link.log2(t*inv%q,q) in targets[i]})
        possible=[t for t in allowed[0] if (t+2)%q in allowed[1]]
        if not possible:
            return "linked" if residue_possible(S,masks,q) else "external"
        if extended:
            k=link.exponent(q)
            logs=tuple(tuple(link.log2(p%q,q) for p in s) for s in S)
            a=tuple(tuple(2*v for v in ell) for ell in logs)
            const=tuple(sum(v*w for v,w in zip(ell,wi)) for ell,wi in zip(logs,W))
            inv0=pow(x%q,-1,q);inv1=pow((x+2)%q,-1,q)
            targets=sorted(set((link.log2(t*inv0%q,q),link.log2((t+2)*inv1%q,q)) for t in possible))
            # Exponent equations for the SAME two unknown vectors at q.
            choices.append((len(targets),q,[tuple((a[i],t[i]-const[i],k) for i in range(2)) for t in targets]))
    # Couple the external primes in pairs, using the same exponents. A
    # skipped combination is never used as a certificate.
    if extended:
        choices.sort(key=lambda t:(t[0],t[1]))
        for (na,qa,A),(nb,qb,B) in combinations(choices[:6],2):
            if na*nb>64:continue
            if not any(all(link.feasible(rows[i]+(a[i],b[i])) for i in range(2))
                       for a,b in product(A,B)):
                if witness is not None:witness.extend([qa,qb])
                return "linked_two"
    return "remain"

def block(ab):
    lo,hi=ab
    c=Counter();out=[]
    for x in range(lo,hi+1,2):
        c["starts"]+=1
        for n,F,G,R in base.generate(x,spf):
            assert n==x
            S=(v.support(x,spf),v.support(x+2,spf))
            c["baseline"]+=1
            q=inspect(x,S,(F,G),spf,extended=not opt.single_external)
            c[q]+=1
            if q=="remain":out.append((x,F,G,R))
    assert c["starts"]==(hi-lo)//2+1
    assert c["baseline"]==sum(c[k] for k in ("exact","support_joint","external","linked","linked_two","remain"))
    return lo,hi,c,out

if __name__=="__main__":
    assert __debug__
    a=argparse.ArgumentParser()
    a.add_argument("--lo",type=int,default=3)
    a.add_argument("--hi",type=int,default=100001)
    a.add_argument("--workers",type=int,default=7)
    a.add_argument("--output",required=True)
    a.add_argument("--single-external",action="store_true")
    opt=a.parse_args()
    lo,hi=opt.lo,opt.hi
    assert 3<=lo<=hi<=9999999 and lo%2==hi%2==1 and opt.workers>0
    spf=v.sieve(hi+2)
    tasks=[(i,min(i+9998,hi)) for i in range(lo,hi+1,10000)]
    total=Counter();last=lo-2
    with open(opt.output,"w") as f,mp.get_context("fork").Pool(opt.workers) as pool:
        for a,b,c,out in pool.imap(block,tasks):
            assert a==last+2
            last=b
            total.update(c)
            for row in out:f.write("%d %d %d %d\n"%row)
            print(a,b,sorted(c.items()),flush=True)
        assert last==hi and total["starts"]==(hi-lo)//2+1
        f.write("0 %d 0 0\n"%(hi+1))
    print("Totals",sorted(total.items()))
