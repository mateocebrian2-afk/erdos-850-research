import csv,sys
from pathlib import Path
G=list(csv.DictReader(open('../stage52/groups52.csv')))
R=list(csv.DictReader(open('../stage52/grouped52.csv')))
K=lambda r:tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
Q=lambda r:tuple(map(int,(r['u'],r['n'],r['Ap'],r['zp'])))
for k in map(int,sys.argv[1:]):
 targetM=8648640*k
 qs={Q(r)for r in R if int(r['M'])==targetM}
 I=[i for i,r in enumerate(G)if K(r)in qs]
 assert len(I)==len(qs)
 with open(f'Certified{k}_53.lean','w')as f:
  f.write('import Scope53\n')
  for i in I:f.write(f'import NativeGroup{i:03d}\n')
  f.write('namespace Stage53\nopen Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
  f.write(f'def entries{k} : List ScopeEntry := [\n')
  f.write(',\n'.join('  ⟨('+','.join(G[i][x]for x in ['u','M','A','z'])+f'),NativeGroup{i:03d}.raw0,NativeGroup{i:03d}.c0⟩'for i in I)+']\n')
  f.write(f'theorem allChecks{k} : entries{k}.all (fun e => excludedFast e.plan 128 e.c)=true := by\n  simp only [entries{k},List.all_cons,List.all_nil,\n    '+',\n    '.join(f'NativeGroup{i:03d}.check0'for i in I)+',Bool.and_self]\n')
  f.write(f'theorem coverage{k} : (rejected (Stage50.projRows Stage50.roots12 {k} Stage50.f{k})).all (fun q => (scopedOriginals entries{k}).contains q)=true := by native_decide\n')
  f.write(f'''theorem period{k}FromCertificates (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocal : ∀ e∈entries{k}, good e.label → localCompatible e) :
    Stage50.ProjRejects good Stage50.roots12 {k} Stage50.f{k} :=
  scopedProjection entries{k} Stage50.roots12 {k} Stage50.f{k} allChecks{k} coverage{k} good hproj hlocal
end Stage53
#print axioms Stage53.allChecks{k}
#print axioms Stage53.coverage{k}
#print axioms Stage53.period{k}FromCertificates
''')
 print(k,len(I),'missing compiled modules',[i for i in I if not Path(f'NativeGroup{i:03d}.olean').exists()])
