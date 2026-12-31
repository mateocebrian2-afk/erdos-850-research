from pathlib import Path
import csv
G=list(csv.DictReader(open('../stage52/groups52.csv')))
R=list(csv.DictReader(open('../stage52/grouped52.csv')))
K=lambda r:tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
Q=lambda r:tuple(map(int,(r['u'],r['n'],r['Ap'],r['zp'])))
qs={Q(r)for r in R if int(r['M'])==8648640*29}
I=[i for i,r in enumerate(G)if K(r)in qs]
assert len(I)==126
B=[I[i:i+30]for i in range(0,len(I),30)]
for b,ids in enumerate(B):
 with open(f'Certified29Part{b}.lean','w')as f:
  f.write('import Scope29_53\n')
  for i in ids:f.write(f'import NativeGroup{i:03d}\n')
  f.write('namespace Stage53\nopen Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
  f.write(f'def entries29Part{b} : List SpecScopeEntry := [\n')
  f.write(',\n'.join('  ⟨('+','.join(G[i][x]for x in ['u','M','A','z'])+f'),NativeGroup{i:03d}.spec0,NativeGroup{i:03d}.c0⟩'for i in ids)+']\n')
  for i in ids:f.write(f'theorem checkSpec{i:03d} : excludedFast (buildRaw NativeGroup{i:03d}.spec0) 128 NativeGroup{i:03d}.c0=true := NativeGroup{i:03d}.check0\n')
  f.write(f'theorem checks29Part{b} : entries29Part{b}.all (fun e => excludedFast (buildRaw e.spec) 128 e.c)=true := by\n  simp only [entries29Part{b},List.all_cons,List.all_nil,\n    '+',\n    '.join(f'checkSpec{i:03d}'for i in ids)+',Bool.and_self]\n')
  f.write(f'end Stage53\n#print axioms Stage53.checks29Part{b}\n')
with open('Certified29_53.lean','w')as f:
 for b in range(len(B)):f.write(f'import Certified29Part{b}\n')
 f.write('namespace Stage53\nopen Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 f.write('def entries29 : List SpecScopeEntry := '+' ++ '.join(f'entries29Part{b}'for b in range(len(B)))+'\n')
 f.write('theorem allChecks29 : entries29.all (fun e => excludedFast (buildRaw e.spec) 128 e.c)=true := by\n  simp only [entries29,List.all_append,'+','.join(f'checks29Part{b}'for b in range(len(B)))+',Bool.and_self]\n')
 f.write('''theorem coverage29 : (rejected (Stage50.projRows Stage50.roots12 29 Stage50.f29)).all (fun q => (scopedOriginalsSpec entries29).contains q)=true := by native_decide
theorem period29FromCertificates (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocal : ∀ e∈entries29, good e.label → localCompatibleSpec e) :
    Stage50.ProjRejects good Stage50.roots12 29 Stage50.f29 :=
  scopedProjectionSpec entries29 Stage50.roots12 29 Stage50.f29 allChecks29 coverage29 good hproj hlocal
end Stage53
#print axioms Stage53.allChecks29
#print axioms Stage53.coverage29
#print axioms Stage53.period29FromCertificates
''')
