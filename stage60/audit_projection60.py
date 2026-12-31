from audit60 import *
def main():
    roots=load('projection_roots60.csv') if False else list(csv.DictReader(open('projection_roots60.csv')))
    expected={}
    for p in roots:
        u,m,A,z=map(int,(p['u'],p['M'],p['A'],p['z']))
        assert p['force17']=='1'
        for i in range(19):
            k=(u,19*m,A,z+i*(m//A));assert k not in expected
            expected[k]=(u,A,z)
    rows=load('proj19_*.csv')
    final={}
    for r in rows:
        k=key(r);assert k in expected and k not in final
        assert r['result']!='EXCLUDED' or r['complete']==1
        if r['result']=='WITNESS':check(r)
        final[k]=r
    g=collections.defaultdict(list)
    for k,r in final.items():g[expected[k]].append(r)
    done=[p for p,v in g.items() if len(v)==19 and all(r['result']=='EXCLUDED' for r in v)]
    print('19 affine coverage',len(final),'of',len(expected),collections.Counter(r['result'] for r in rows),flush=True)
    print('19 forced roots',len(done),'of',len(roots),flush=True)
    for u in (3,9): print('u',u,'19 forced roots',sum(p[0]==u for p in done))
    with open('projection19_status.csv','w') as f:
        w=csv.writer(f);w.writerow(['u','A','z','covered','excluded','forced'])
        for p in sorted(set(expected.values())):
            rs=g[p];w.writerow([*p,len(rs),sum(r['result']=='EXCLUDED' for r in rs),int(p in done)])
if __name__=='__main__':main()
