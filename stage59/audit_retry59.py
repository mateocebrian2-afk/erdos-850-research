from audit59 import *
import pathlib
front=labels([record(x) for x in csv.DictReader(open('frontier59.csv'))])
retry=labels(load('retry_*.csv'))
assert set(retry)<=set(front)
assert all(x['M']==665280 for x in retry.values())
for u in (3,9):
    rs=[x for x in retry.values() if x['u']==u]
    print('retry',u,collections.Counter(x['result'] for x in rs),'unprocessed',sum(k[0]==u for k in set(front)-set(retry)),flush=True)
for r in retry.values():
    if r['result']!='WITNESS':continue
    check_witness(r)
    A,S,u,J,E,m=(r[k] for k in ('A','S','u','J','E','M'))
    req=8 if A%5 else 32 if A%7 else 64
    assert E%req==0
    for p in (5,7,11,13,17,19,23,29):
        if m%p==0 and m%(p-1)==0 and J%p==0:
            y=(pow(3,E+u,p)-1)%p
            assert y and pow(y,A,p)==pow(2,J+S,p)
print('direct retry witnesses',sum(r['result']=='WITNESS' for r in retry.values()))
# Preserve unprocessed originals, and every LIMIT or WITNESS.
remaining={k:retry.get(k,r) for k,r in front.items() if retry.get(k,r)['result']!='EXCLUDED'}
print('remaining after retry',len(remaining))
with open('frontier59_retry.csv','w') as f:
    w=csv.DictWriter(f,fieldnames=list(next(iter(front.values()))));w.writeheader()
    w.writerows(remaining[k] for k in sorted(remaining))
