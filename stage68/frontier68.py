from math import gcd
from pathlib import Path
import csv
rows=[]
for b in (6,12):
 for u in range(3,16,2):
  for d in range(b*b+b*u,195+u*(b+1)):
   if gcd(d,6)==1:
    rows.append((b,u,d,int(gcd(d,u)==1)))
assert len(rows)==532 and sum(r[3] for r in rows)==482
with Path(__file__).with_name('frontier68.csv').open('w',newline='') as f:
 w=csv.writer(f); w.writerow(['b','u','d','bennett_coprime']);w.writerows(rows)
print('532 charts, of which 482 satisfy the additional Bennett condition')
