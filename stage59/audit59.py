"""Independent exact root/refinement coverage and direct subgroup witness audit."""
import csv, glob, math, collections, json, sympy as sp
from functools import lru_cache
M=60480
@lru_cache(None)
def primes(m):
    # All auxiliary fields in the root/round-11 plan, not all divisors.
    return tuple(p for p in (5,17,7,13,29,43,113,337,19,37,73,127,1009,11,31,41,61,71,181,211,241,281,421,631,2521,109,271,379,433,541,757,2161,7561,15121,97,673,2017,3361,30241,193,449,577,8641,12097,20161,23,67,89,199,331,353,397,463,617,661,881,991,1321,2113,2311,2377,2971,3169,3697,4159,4621,5281,6337,7393,8317,9241,16633,18481,19009,23761,47521,55441,66529) if m%(p-1)==0)
@lru_cache(None)
def root(p):
    assert sp.isprime(p)
    g=int(sp.primitive_root(p))
    assert all(pow(g,(p-1)//int(f),p)!=1 for f in sp.factorint(p-1))
    return g
def orbit_ok(p,A,S,u,J,E):
    g=math.gcd(A,p-1)
    a=((-J*pow(S,-1,g))%g) if g>1 else 0
    x=pow(2,a,p); step=pow(root(p),g,p)
    v=pow(3,E,p); w=pow(2,J,p)
    for _ in range((p-1)//g):
        y=(v*pow(x+1,u,p)-1)%p
        if x!=p-1 and y and pow(y,A,p)==w*pow(x,S,p)%p:return True
        x=x*step%p
    return False
def record(x):
    return {k:int(v) if k!='result' else v for k,v in x.items()}
def check_witness(r):
    A,S,u,J,E,m=(r[k] for k in ('A','S','u','J','E','M'))
    assert 0<=J<m and 0<=E<m and math.gcd(J,A)==1 and math.gcd(J,math.gcd(m,S))==1
    assert E%8==0 and math.gcd(E,u)==1
    m0=math.gcd(m,60480); h=math.gcd(m0,4096)
    e0=E%m0; j0=J%m0
    assert e0%h==0 or any(e0%v==0 and e0%(2*v)!=0 and (j0+S*a)%math.gcd(m0,A)==0 and (5*e0+u*v)%math.gcd(h,8*v)==0 for a,v in [(5,8),(7,32),(11,512),(13,2048)])
    for p in (5,7):
        assert J%p!=0 or pow((pow(3,E+u,p)-1)%p,A,p)==pow(2,J+S,p)
    for p in primes(m):assert orbit_ok(p,A,S,u,J,E),(r,p)
def load(globp):
    return [record(x) for path in sorted(glob.glob(globp)) for x in csv.DictReader(open(path)) if None not in x.values()]
def labels(rows):
    result={}
    for r in rows:
        k=(r['u'],r['A'],r['z'])
        assert k not in result
        assert r['M']%r['A']==0 and (r['S']%(r['M']//r['A']))==r['z'] and math.gcd(r['S'],r['A'])==1
        result[k]=r
    return result
def main():
    roots=labels(load('filtered_*.csv'))
    expected={(u,A,z) for u in (3,9) for A in sp.divisors(M) if A%6==0 for z in range(M//A) if math.gcd(z,math.gcd(A,M//A))==1}
    assert set(roots)==expected
    frontier={k for k,r in roots.items() if r['result']!='EXCLUDED'}
    children=set()
    for u,A,z in frontier:
        r=M//A
        children.update((u,A,z+i*r) for i in range(11))
        children.add((u,11*A,11*z%r))
    assert len(children)==12*len(frontier)
    rows=labels(load('ref11_*.csv'))
    assert set(rows)<=children
    for name,d in [('root',roots),('round11',rows)]:
        counts={u:dict(collections.Counter(r['result'] for r in d.values() if r['u']==u)) for u in (3,9)}
        print(name,counts,flush=True)
    print('unprocessed round11',len(children-set(rows)),flush=True)
    for name,d in [('root',roots),('round11',rows)]:
        ws=[r for r in d.values() if r['result']=='WITNESS']
        for r in ws:check_witness(r)
        print(name,'independent direct witnesses',len(ws),flush=True)
    remaining=[rows[k] for k in sorted(rows) if rows[k]['result']!='EXCLUDED']
    print('remaining processed round11',len(remaining))
    with open('frontier59.csv','w') as f:
        w=csv.DictWriter(f,fieldnames=list(next(iter(roots.values()))));w.writeheader();w.writerows(remaining)
    with open('missing59.txt','w') as f:
        for u,A,z in sorted(children-set(rows)):f.write(f'{u} {A} {z}\n')
if __name__=='__main__':main()
