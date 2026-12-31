import csv
from pathlib import Path
p=Path(__file__).parent
rows=[tuple(map(int,(r['b'],r['u'],r['d']))) for r in csv.DictReader((p/'../stage70/survivors70.csv').open())]
assert len(rows)==len(set(rows))==188
def overhead(u):return 1 if u==3 else 2 if u<=13 else 3
new=[r for r in rows if 60+r[1]-1<r[2]-6*r[1]+overhead(r[1])]
assert len(new)==168
assert sum(d-6*u<=118 for b,u,d in new)==107
with (p/'survivors71.csv').open('w',newline='') as f:
 w=csv.writer(f,lineterminator='\n');w.writerow(['b','u','d','gap_le_118']);w.writerows((b,u,d,int(d-6*u<=118)) for b,u,d in new)
print('188 -> 168; 20 exclusions; 107 charts have gap <=118')
