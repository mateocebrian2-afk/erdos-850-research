from pathlib import Path
import csv
D=Path('.')
G=list(csv.DictReader(open('groups52.csv')))
done=sorted(int(l.split()[0].removeprefix('GroupCert').removesuffix('.lean'))for l in open('group_status52.txt')if l.split()[1]=='0')
assert len(done)==len(set(done))
K=lambda r:tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
V={K(G[i])for i in done}
R=list(csv.DictReader(open('grouped52.csv')))
Q=lambda r:tuple(map(int,(r['u'],r['n'],r['Ap'],r['zp'])))
covered={K(r)for r in R if Q(r) in V}
special={tuple(map(int,(r[1],147026880,r[4],r[5])))for r in csv.reader(open('special52digits.csv'))}
assert len(special)==18
total=covered|special
with open('Verified52.lean','w')as f:
 f.write('import Grouped52\nnamespace Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 def L(xs):return '['+','.join(str(x).replace(' ','')for x in xs)+']'
 f.write('def verifiedTargets : List Stage50.Chart := '+L(sorted(V))+'\n')
 f.write('def specials : List Stage50.Chart := '+L(sorted(special))+'\n')
 f.write('def verifiedOriginals : List Stage50.Chart := (links.filter (fun r => verifiedTargets.contains (tup r.2))).map (fun r => tup r.1)\n')
 f.write('def allVerified : List Stage50.Chart := (verifiedOriginals++specials).eraseDups\n')
 f.write(f'theorem verifiedCounts : verifiedTargets.length={len(V)} ∧ verifiedOriginals.length={len(covered)} ∧ allVerified.length={len(total)} := by native_decide\n')
 f.write('theorem allVerifiedInExpected : allVerified.all (fun c => expected.contains c)=true := by native_decide\n')
 f.write('theorem specialCoverage : Stage50.sameSet specials (Stage50.children (7,8648640,665280,7) 17)=true := by native_decide\n')
 f.write('#print axioms verifiedCounts\n#print axioms allVerifiedInExpected\n#print axioms specialCoverage\nend Stage52\n')
print('verified grouped targets',len(V),'original coverage',len(covered),'special',len(special),'unique union',len(total),'remaining',1146-len(total))
