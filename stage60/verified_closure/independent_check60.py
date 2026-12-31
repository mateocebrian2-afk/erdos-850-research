"""Recheck the downloaded complete table independently against the published roots."""
import csv, math, collections, pathlib, hashlib
root=pathlib.Path(__file__).resolve().parent
assert hashlib.sha256((root/'summary.zip').read_bytes()).hexdigest()=='ffc4335305d1fc42232fbba2b63d5e670b0e9c9f588fde87b36f8902043fef11'
p=list(csv.DictReader(open(root.parent/'projection_roots60.csv')))
assert len(p)==16
expected=set()
for k in (23,29,31):
 for r in p:
  u,m,A,z=map(int,(r['u'],r['M'],r['A'],r['z']))
  if k==31 and A!=1441440:continue
  for i in range(k):
   expected.add((u,m*k,A,z+i*(m//A)))
rows=list(csv.DictReader(open(root/'closure_merged60.csv')))
seen=set();count=collections.Counter()
for r in rows:
 u,M,A,z,S=map(int,(r['u'],r['M'],r['A'],r['z'],r['S']))
 label=(u,M,A,z)
 assert label in expected and label not in seen
 assert r['result']=='EXCLUDED' and r['complete']=='1' and int(r['J'])==-1 and int(r['E'])==-1
 assert M%A==0 and math.gcd(A,S)==1 and S%(M//A)==z
 seen.add(label);count[M//8648640]+=1
assert seen==expected and len(rows)==956
assert count=={23:368,29:464,31:124}
assert len(list(csv.DictReader(open(root/'closure_pending60.csv'))))==0
print('Verified artifact SHA256, exact 956 affine labels, primitive representatives and EXCLUDED statuses; no pending rows.')
print(dict(count))
