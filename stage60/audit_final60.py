from audit60 import *
def main():
    before=load('frontier60.csv')
    prior={key(r):r for r in before}
    direct=load('direct_*.csv')
    assert set(key(r) for r in direct)=={key(r) for r in before if r['result']=='LIMIT'}
    assert len(direct)==26 and all(r['result']=='EXCLUDED' and r['complete']==1 for r in direct)
    print('all 26 difficult affine children independently re-traversed: excluded')
    anom=load('anomaly17.csv')
    assert {key(r) for r in anom}==children(9,8648640,120,3607,17)
    assert all(r['result']=='EXCLUDED' and r['complete']==1 for r in anom)
    print('18 children of exceptional A=120: excluded')
    large=load('frontier60_large.csv')
    assert set(key(r) for r in large)=={key(r) for r in before if r['result']=='WITNESS'}-{(9,8648640,120,3607)}
    print('remaining after period13',len(large))
    existing={key(r):r for r in large}
    expected=set()
    bychild={}
    for k in existing:
        for c in children(*k,17):
            assert c not in bychild
            bychild[c]=k
            expected.add(c)
    results={}
    for r in load('ref17_*.csv')+load('top17.csv'):
        k=key(r);assert k in expected and k not in results
        assert r['result']!='EXCLUDED' or r.get('parentComplete',r.get('complete'))==1
        results[k]=r
    assert set(results)==expected
    for new in load('direct17_*.csv')+load('direct17rest_*.csv'):
        k=key(new);assert k in results
        assert results[k]['result']=='LIMIT'
        if new['result']!='LIMIT':results[k]=new
    for r in results.values():
        if r['result']=='WITNESS':check(r)
    grouped=collections.defaultdict(list)
    for k,r in results.items():grouped[bychild[k]].append(r)
    remain=[];force=[];unforced=[]
    for p,rows in grouped.items():
        assert len(rows)==18
        if all(r['result']=='EXCLUDED' for r in rows):continue
        remain.append(p)
        if all(r['result']=='EXCLUDED' for r in rows if r['A']==p[2]):
            force.append(p)
        else:unforced.append(p)
    print('period17 rows',len(results),collections.Counter(x['result'] for x in results.values()))
    print('roots fully excluded',len(existing)-len(remain),'remaining roots',len(remain),'forcing 17',len(force),'not forced',len(unforced))
    for u in (3,9):
        print('u',u,'remaining',sum(p[0]==u for p in remain),'forcing',sum(p[0]==u for p in force))
    with open('frontier17_60.csv','w') as f:
        out=csv.DictWriter(f,fieldnames=['u','M','A','z','S','result','J','E'])
        out.writeheader()
        for k,r in sorted(results.items()):
            if r['result']!='EXCLUDED':out.writerow({i:r[i] for i in out.fieldnames})
    with open('projection_roots60.csv','w') as f:
        w=csv.writer(f);w.writerow(['u','M','A','z','S','J','E','force17'])
        for p in sorted(remain):
            r=existing[p];w.writerow([r[n] for n in ('u','M','A','z','S','J','E')]+[int(p in force)])
if __name__=='__main__':main()
