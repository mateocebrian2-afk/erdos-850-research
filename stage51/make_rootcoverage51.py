from pathlib import Path
import csv
D=Path(__file__).parent
rows=[r for f in D.glob('../stage50/first_*.csv')for r in csv.DictReader(open(f)) if r['result']=='EXCLUDED']
rows.sort(key=lambda r:(int(r['A']),int(r['u']),int(r['z'])))
done=sorted(int(l.split()[0].removeprefix('Root').removesuffix('.lean'))for l in open('root_status51.txt')if l.split()[1]=='0')
assert len(done)==len(set(done))==13
selected=[r for i in done for r in rows[i*400:(i+1)*400]]
assert len(selected)==5200 and len({(r['u'],r['A'],r['z'])for r in selected})==5200
parts=[]
for i in range(0,len(selected),100):
 s=';'.join(','.join(map(str,(int(r['u']),int(r['A']),int(r['S']),pow(int(r['S']),-1,int(r['A'])))))for r in selected[i:i+100])
 parts.append('"'+s+'"')
with open('RootCoverage51.lean','w') as f:
 f.write('import Plans51\nimport FullCoverage50\nnamespace Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 f.write('def checkedRoots : List Case := parse ('+' ++ ";" ++ '.join(parts)+')\n')
 f.write('''def rootChart (c : Case) : Stage50.Chart := (c.u,60480,c.A,c.S%(60480/c.A))
def rejectedRoots : Std.HashSet Stage50.Chart :=
  ((Stage50.init.zip (Stage50.bits Stage50.f0)).filter (fun x => !x.2)).foldl
    (fun s x => s.insert x.1) {}
theorem checkedRootCount : checkedRoots.length=5200 := by native_decide
theorem checkedRootSubset : checkedRoots.all (fun c => rejectedRoots.contains (rootChart c))=true := by native_decide
#print axioms checkedRootCount
#print axioms checkedRootSubset
end Stage51
''')
print('Completed root batches:',done,'distinct',len(selected))
