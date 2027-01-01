from pathlib import Path
import csv
root=Path(__file__).parent
rows=[tuple(map(int,(r['b'],r['u'],r['d']))) for r in csv.DictReader(open(root/'../stage73/survivors73.csv'))]
def threshold(u):return 84 if u==3 else min(84,70+u)
new=[r for r in rows if r[2]-6*r[1]>threshold(r[1])]
assert len(rows)==142 and len(new)==137
small=[r for r in new if r[2]-6*r[1]<=144]
assert len(small)==123 and sum(r[1]%3==0 for r in small)==52
with (root/'survivors74.csv').open('w',newline='') as f:
 w=csv.writer(f,lineterminator='\n');w.writerow(['b','u','d','gap_le_144','conditional_mp_one_c_ge_4'])
 w.writerows((b,u,d,int(d-6*u<=144),int(d-6*u<=144 and u%3==0)) for b,u,d in new)
prior=list(csv.DictReader(open(root/'../stage73/paired73.csv')))
newset=set(new)
pairs=[r for r in prior if tuple(map(int,(r['b'],r['u'],r['d']))) in newset]
conditional=[r for r in pairs if not (int(r['d'])-6*int(r['u'])<=144 and int(r['m_p'])%2==0)]
assert len(prior)==1083 and len(pairs)==1065 and len(conditional)==694
with (root/'pairs74.csv').open('w',newline='') as f:
 w=csv.DictWriter(f,fieldnames=list(prior[0])+['excluded_if_c_ge_4'],lineterminator='\n');w.writeheader()
 for r in pairs:w.writerow(dict(r,excluded_if_c_ge_4=int(int(r['d'])-6*int(r['u'])<=144 and int(r['m_p'])%2==0)))
print('142 -> 137; gap<=144: 123; gap<=144 and 3|u: 52')
print('1065 surviving order pairs; conditional c>=4: 694')
