from pathlib import Path
import csv,collections
G=list(csv.DictReader(open('../stage52/groups52.csv')))
R=list(csv.DictReader(open('../stage52/grouped52.csv')))
grow=[r for r in R if r['M']==r['n']]
K=lambda r:tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
Q=lambda r:tuple(map(int,(r['u'],r['n'],r['Ap'],r['zp'])))
ids=set()
gids=set()
for f in Path('.').glob('native_*status53.txt'):
 for l in f.read_text().splitlines():
  p,code,*_=l.split()
  if code!='0':continue
  if p.startswith('NativeGrow'):gids.add(int(p.split('.')[0][-2:]))
  else:ids.add(int(p.split('.')[0][-3:]))
V={K(G[i])for i in ids}|{K(grow[i])for i in gids}
covered={K(r)for r in R if Q(r) in V}
special={tuple(map(int,(r[1],147026880,r[4],r[5])))for r in csv.reader(open('../stage52/special52digits.csv'))}
total=covered|special
counts=collections.Counter(tuple(c)[1] for c in total)
def le(xs):return '['+','.join(str(x).replace(' ','')for x in xs)+']'
with open('Verified53.lean','w')as f:
 f.write('import Verified52\nnamespace Stage53\nopen Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 f.write('def verifiedTargets53 : List Stage50.Chart := '+le(sorted(V))+'\n')
 f.write('def fromGrouped53 : List Stage50.Chart := (links.filter (fun r => verifiedTargets53.contains (tup r.2))).map (fun r => tup r.1)\n')
 f.write('def verified53 : List Stage50.Chart := (fromGrouped53++specials).eraseDups\n')
 f.write(f'theorem counts53 : verifiedTargets53.length={len(V)} ∧ fromGrouped53.length={len(covered)} ∧ verified53.length={len(total)} := by native_decide\n')
 f.write('theorem allVerifiedInExpected53 : verified53.all (fun c => expected.contains c)=true := by native_decide\n')
 f.write('theorem projectionCounts53 : '+' ∧ '.join(f'(verified53.filter (fun c => Stage50.m c=={M})).length={counts[M]}'for M in [147026880,164324160,198918720,250810560])+' := by native_decide\n')
 if len(total)==1146:f.write('theorem all1146 : Stage50.sameSet verified53 expected=true := by native_decide\n#print axioms all1146\n')
 f.write('#print axioms counts53\n#print axioms allVerifiedInExpected53\n#print axioms projectionCounts53\nend Stage53\n')
print('native grouped targets',len(V),'original labels via grouped',len(covered),'including special 18 unique union',len(total),'remaining',1146-len(total))
for M in [147026880,164324160,198918720,250810560]:print('multiplier',M//8648640,'covered',counts[M],'of',sum(int(r['M'])==M for r in R))
