"""Positive control near 139M: each anchor's own exponent pattern (partner y=x)
must pass every residue and linked filter of the pipeline."""
import os,sys,random; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..'))
from math import prod
from collections import Counter
import verify_smaller as v, support_residue_sieve as s, linked_exponent_sieve as l, multi_linked as m
class SPF:
    def __getitem__(self,n):
        if n%2==0:return 2
        f=3
        while f*f<=n:
            if n%f==0:return f
            f+=2
        return n
spf=SPF();rng=random.Random(int(sys.argv[2]))
c=Counter()
for _ in range(int(sys.argv[1])):
    x=rng.randrange(139000001,140000001)
    S=tuple(v.support(x+i,spf) for i in range(3))
    F=tuple(prod(v.sf(x+i,spf)) for i in range(3))
    c["anchors"]+=1
    assert s.first_failure(S,F) is None,(x,"residue")
    assert l.first_failure(x,S,F,spf) is None,(x,"linked")
    why,rows,choices=m.prepare(x,S,F,spf)
    assert why is None,(x,why)
    r,n=m.search(rows,choices,10000)
    assert r!="inconsistent",(x,"joint")
    c["joint_"+r]+=1
print(sorted(c.items()))
