"""Exact decision of the candidates printed by bennett_enum.cpp.

Input lines "C d b alpha" (and one TOTALS line). For each candidate we recompute
everything with exact integers, independently of the C++ code:
  * the fundamental unit by continued fractions (quartic_squarefree.fundamental);
  * for b>1 the ranks and alpha(b) by quartic_squarefree.rank_prime/rank_combine,
    and assert that they agree with the C++ alpha;
  * X=T_alpha exactly, and keep t=X-1 iff X/b is a perfect square.
Output: "Point D t b" rows sorted, as in quartic_squarefree.py.
"""
import sys
import multiprocessing as mp
from math import gcd
import quartic_squarefree as q

def facts_sf(n):
    f=[];p=2
    while p*p<=n:
        if n%p==0:
            n//=p
            assert n%p,"b not squarefree"
            f.append(p)
        p+=1 if p==2 else 2
    if n>1:f.append(n)
    return tuple(f)

def decide(row):
    d,b,al=row
    assert d>1 and b>=1 and gcd(b,d)==1
    assert facts_sf(d) is not None
    unit=q.fundamental(d)
    if b==1:
        assert al in (1,2)
        X=unit[0] if al==1 else 2*unit[0]**2-1
    else:
        F=facts_sf(b)
        a=q.rank_combine(tuple(q.rank_prime(unit,d,p) for p in F))
        assert a==al,(d,b,al,a)
        X=q.unit_power(unit,a,d)[0]
    return q.emit_if_square(X,b,d)

if __name__=="__main__":
    assert __debug__
    rows=[];totals=[]
    for line in open(sys.argv[1]):
        w=line.split()
        if w[0]=="C":rows.append(tuple(map(int,w[1:])))
        elif w[0]=="TOTALS":totals.append(line.strip())
    assert len(rows)==len(set(rows))
    with mp.get_context("fork").Pool(int(sys.argv[2]) if len(sys.argv)>2 else 4) as pool:
        res=pool.map(decide,rows,chunksize=8)
    pts=sorted(r for r in res if r)
    assert len(pts)==len(set(pts))
    for t in totals:print(t)
    print("Candidates",len(rows),"exact_nonsquare",len(rows)-len(pts))
    for r in pts:print("Point",*r)
    print("Distinct_D",len({r[0] for r in pts}))
    print("Max_start",max((r[1] for r in pts),default=0))
    assert len(totals)==1
    print("Completed",int(totals[0].split()[1].split("=")[1]))
