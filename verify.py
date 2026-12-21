"""Independent exact checker: only Python standard library. Run python verify.py."""
from itertools import product,combinations
from math import gcd,isqrt
from collections import deque,Counter
from functools import lru_cache
import json,pathlib,sys
def factors(n):
    ans={}
    i=2
    while n>1 and i<=isqrt(n):
        while n%i==0:
            ans[i]=ans.get(i,0)+1;n//=i
        i+=1
    if n>1:ans[n]=1
    return ans
def isprime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def subsets(seq):
    return [s for k in range(1,len(seq)+1) for s in combinations(seq,k)]
def patterns(M,g):
    D=factors(M-g); E=sorted(factors(g+2*M))
    result=set()
    for B in subsets(sorted(D)):
        if not any(D[p]%2==0 and p!=g for p in B):continue
        for A in subsets(E):
            for C in subsets(E):
                if not (set(A)&set(B) or set(A)&set(C) or set(B)&set(C)):
                    result.add((A,B,C))
    return result
def middle_impossible(M,g,B):
    D=M-g
    for p,b in factors(D).items():
        if p not in B or b%2 or p==g:continue
        q=8 if p==2 else p
        assert gcd(M,q)==1
        z=(D//(p**b))*pow(M,-1,q)%q
        if z in {a*a%q for a in range(q) if gcd(a,q)==1}:return False
    return True
@lru_cache(None)
def allowed(M,S,q,strong):
    # Direct graph traversal of residues, independent of order/kernel search.
    if strong and any(gcd(p,M)>1 for p in S):return frozenset()
    if q in S:return frozenset({0})
    m=M if strong else 1
    z=(1%m,1%q)
    seen={z};queue=deque([z])
    while queue:
        a,b=queue.popleft()
        for p in S:
            w=(a*p%m,b*p%q)
            if w not in seen:seen.add(w);queue.append(w)
    return frozenset(b for a,b in seen if a==1%m)
def mod_impossible(M,g,pat,q,strong,composite=False):
    if composite:
        assert q>1 and gcd(g,q)==1 and all(gcd(p,q)==1 for S in pat for p in S)
    else:assert isprime(q)
    S=[allowed(M,s,q,strong) for s in pat]
    for m in range(2*q): # covers all residues and parity; q=2 covers m mod 4
        if (m+g)%2!=1:continue
        N=(m*(m+1),m*m-1,m*(m-1))
        assert all(n%g==0 for n in N)
        c=[(1+M*(n//g))%q for n in N]
        if all(c[i] in S[i] and (c[i]!=0 or (m+i-1)%q==0) for i in range(3)):
            return False
    return True
def order(p,M):
    assert gcd(p,M)==1
    a=p%M;j=1
    while a!=1:
        a=a*p%M;j+=1
        assert j<=M
    return j
def power_impossible(M,g,pat):
    A,B,C=pat
    if len(A)!=1 or len(C)!=1:return False
    a=order(A[0],M);b=order(C[0],M)
    k=gcd(a,b)
    if k<3:return False
    u=2+(8*M)//(27*g) # inclusive overbound for m
    upper=1+M*u*(u-1)//g
    return C[0]**b > upper
def run():
    assert allowed(7,(2,),5,True)==frozenset({1,2,3,4})
    assert allowed(7,(2,),2,True)==frozenset({0})
    assert allowed(6,(2,),5,True)==frozenset()
    counts=Counter()
    path=pathlib.Path(__file__).with_name('certificates.jsonl')
    data=[json.loads(line) for line in path.read_text().splitlines()]
    assert [(d['M'],d['g']) for d in data]==[(M,g) for M in range(301,1001) for g in (1,2)]
    unresolved=[]
    for d in data:
        M,g=d['M'],d['g']; expected=patterns(M,g);seen=set()
        for cert in d['certificates']:
            pat=tuple(tuple(s) for s in cert[:3])
            assert pat in expected and pat not in seen,(M,g,pat)
            seen.add(pat)
            if cert[3]=='valuation':
                assert middle_impossible(M,g,pat[1]),(M,g,cert)
                counts['valuation']+=1
            elif cert[3]=='power':
                assert power_impossible(M,g,pat),(M,g,cert)
                counts['power']+=1
            else:
                strong=cert[3] in ('order','kernel','composite')
                q=cert[4] if strong else cert[3]
                assert mod_impossible(M,g,pat,q,strong,cert[3]=='composite'),(M,g,cert)
                counts['composite' if cert[3]=='composite' else 'strong_mod' if strong else 'mod']+=1
        for p in d['survivors']:
            pat=tuple(tuple(s) for s in p)
            assert pat in expected and pat not in seen
            seen.add(pat);unresolved.append((M,g,pat))
        assert expected==seen,(M,g,expected-seen,seen-expected)
    print('Checked exact certificate categories:',dict(counts))
    print('Unresolved patterns:',unresolved)
    print('Unresolved multipliers:',sorted(set(M for M,_,_ in unresolved)))
    assert not unresolved
    print('PASS: all multipliers 301..1000 excluded in the coordinatewise-divisible branch.')
if __name__=='__main__':run()
