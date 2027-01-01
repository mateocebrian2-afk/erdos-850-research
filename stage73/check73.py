from pathlib import Path
import csv
root=Path(__file__).parent
rows=[tuple(map(int,(r['b'],r['u'],r['d']))) for r in csv.DictReader(open(root/'../stage71/survivors71.csv'))]
def overhead(u):return 1 if u==3 else 2 if u<=13 else 3
new=[r for r in rows if 72+r[1]-1<r[2]-6*r[1]+overhead(r[1])]
assert len(rows)==168 and len(new)==142
assert (6,3,83) not in new and (6,3,85) not in new
with (root/'survivors73.csv').open('w',newline='') as f:
 w=csv.writer(f,lineterminator='\n');w.writerow(['b','u','d']);w.writerows(new)
before=list(csv.DictReader(open(root/'../stage72/paired72.csv')))
after=[r for r in before if (int(r['b']),int(r['u']),int(r['d'])) in set(new)]
with (root/'paired73.csv').open('w',newline='') as f:
 w=csv.DictWriter(f,fieldnames=before[0].keys(),lineterminator='\n');w.writeheader();w.writerows(after)
print('168 -> 142; excluded 26, both d=83 and d=85')
print('Inherited paired charts',len(before),'->',len(after))
for q in range(3,16,2):
 print('u',q,':',sum(r[1]==q for r in rows),'->',sum(r[1]==q for r in new))
