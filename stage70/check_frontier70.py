from pathlib import Path
import csv
root=Path(__file__).parent
prior=root/'../stage69/survivors69.csv'
if not prior.exists(): prior=root/'prior69.csv'
rows=[tuple(map(int,(r['b'],r['u'],r['d']))) for r in csv.DictReader(prior.open())]
assert len(rows)==len(set(rows))==264
new=[r for r in rows if r[0]==6 and r[2]>=6*r[1]+59]
assert len(new)==188
with (root/'survivors70.csv').open('w',newline='') as f:
 w=csv.writer(f,lineterminator='\n');w.writerow(['b','u','d']);w.writerows(new)
print('264 -> 188, excluded',len(rows)-len(new))
print('31 b=12 charts and 45 b=6 charts excluded')
