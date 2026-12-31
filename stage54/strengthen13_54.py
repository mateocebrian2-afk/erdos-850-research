from pathlib import Path
import csv,collections
R=list(csv.DictReader(open('Round13_54.csv')))
D={l.split()[0].removesuffix('.lean')for l in open('round13_status54.txt')if l.split()[1]=='0'}
rows=collections.defaultdict(list)
for r in R:rows[r['batch']].append(r)
with open('round13_requirements54.csv','w')as f:
 w=csv.writer(f);w.writerow(['batch','req','proof'])
 for name,rs in rows.items():
  A=int(rs[0]['A']);req=8 if name in D or A%5 else 64 if A%7==0 else 32
  proof='checkedDense'if req==64 else 'checked'
  w.writerow([name,req,proof])
  if name in D or req==8:continue
  p=Path(name+'.lean');s=p.read_text()
  if req==32:s=s.replace('excludedDense raw 8 128','excludedDense raw 32 128')
  else:
   s=s.replace('import Dense53','import Fast53').replace('excludedDense raw 8 128','excludedFast raw 128')
   s=s.replace('#print axioms checked','''theorem checkedDense : cases.all (excludedDense raw 64 128)=true := by
  apply List.all_eq_true.mpr
  intro c hc
  rw [←excludedFastEq]
  exact List.all_eq_true.mp checked c hc
#print axioms checkedDense''')
  p.write_text(s)
print('completed',len(D),'remaining',len(rows)-len(D))
print(collections.Counter((8 if n in D or int(rs[0]['A'])%5 else 64 if int(rs[0]['A'])%7==0 else 32)for n,rs in rows.items()))
Path('round13_todo54.txt').write_text('\n'.join(n+'.lean'for n in rows if n not in D)+'\n')
