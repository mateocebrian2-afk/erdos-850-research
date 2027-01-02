#!/usr/bin/env python3
"""Exact closure of v <= 120 regardless of C, using the C<=10000 sweep."""
import runpy
from pathlib import Path
module=runpy.run_path(str(Path(__file__).with_name('verify.py')),run_name='external_five_certificates')
check,small,bad=(module[n] for n in ('check','small','bad'))
from collections import defaultdict

def factor(n):
    out=[]
    d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0: n//=d
        d=3 if d==2 else d+2
    if n>1: out.append(n)
    return out

def chart(C):
    qr=C%5 in (1,4)
    return ((4 if qr else 2) if C%8==5 else (2 if qr else 4))

def candidates_extra(C):
    r5=chart(C)
    x=8 if r5==2 else 4
    lim=10**69
    while x<lim:
        y=3
        while x*y<lim:
            z=C*C
            while x*y*z<lim:
                r=x*y*z+1
                if r%5==r5 and all(r==p or r%p for p in small) and all((2*r-1)%p for p in bad):
                    yield r
                z*=C*C
            y*=9
        x*=4

def main():
    charts=defaultdict(set)
    for v in range(4,121,2):
        for n in ((1<<(v//2))-1,(1<<(v//2))+1):
            for C in factor(n):
                if C>10000 and C%8 in (5,7):
                    charts[C].add(v)
    print("extra prime charts from factoring 2^v-1:", sorted((C,sorted(V)) for C,V in charts.items()),flush=True)
    assert len(charts)==15 and max(charts)==2147483647
    skipped=certified=0
    for C,V in sorted(charts.items()):
        r5=chart(C)
        if r5==4 and all(v%4 for v in V):
            skipped+=1
            continue
        for B,S in [(2*10**33,10**110),(2*10**19,10**70),(8*10**18,10**69)]:
            assert check(B,S,C)
        powers=set()
        cap=1<<520
        count=0
        for r in candidates_extra(C):
            for k in (100,104,108):
                if check(8*10**18,10**k,C,r): break
            else:
                raise AssertionError((C,r))
            count+=1
            p=r
            while p<cap:
                powers.add(p)
                p*=r*r
        certified+=count
        hits=[]
        for c in range(1 if C%8==5 else 2,520,2):
            x=3**c
            if x>=cap: break
            y=C**1
            while x*y<cap:
                z=x*y+1
                v=(z&-z).bit_length()-1
                if v>=4 and v%2==0 and (z>>v) in powers:
                    hits.append((C,c,v,z>>v))
                y*=C*C
        assert not hits,hits
        print("extra C",C,"lattices",count,"odd powers",len(powers),"hits 0",flush=True)
    print("extra prime charts",len(charts),"skipped by mod 5",skipped,"certified r",certified,"hits 0",flush=True)
    assert skipped==4 and certified==5832

if __name__=="__main__": main()
