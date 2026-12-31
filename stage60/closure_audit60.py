"""Aggregate the durable final projection runs without treating a limit as an exclusion."""
import csv, glob, math, collections, json, pathlib
def key(r):return tuple(int(r[x]) for x in ('u','M','A','z'))
ps=list(csv.DictReader(open('projection_roots60.csv')))
expected={}
for k in (23,29,31):
    for p in ps:
        u,m,A,z=map(int,(p['u'],p['M'],p['A'],p['z']))
        assert p['force17']=='1'
        if k==31 and A!=1441440:continue
        for i in range(k):
            t=(u,m*k,A,z+i*(m//A));assert t not in expected
            expected[t]=(k,u,A,z)
assert len(expected)==956 # 368+464+124
received={}
for f in ['closure_partial60.csv']+sorted(glob.glob('ci_results/result*.csv')):
    for r in csv.DictReader(open(f)):
        t=key(r);assert t in expected and t not in received
        assert int(r['M'])%int(r['A'])==0 and math.gcd(int(r['A']),int(r['S']))==1
        assert int(r['S'])%(int(r['M'])//int(r['A']))==int(r['z'])
        assert r['result'] in ('EXCLUDED','LIMIT','WITNESS')
        assert r['result']!='EXCLUDED' or r['complete']=='1'
        received[t]=r
assert set(received)==set(expected), (len(received),len(expected))
counts={str(k):dict(collections.Counter(received[t]['result'] for t in expected if expected[t][0]==k)) for k in (23,29,31)}
all_excluded=all(r['result']=='EXCLUDED' for r in received.values())
summary={'counts':counts,'all_affine_excluded':all_excluded,'total':len(received),'missing':0}
print(json.dumps(summary,sort_keys=True),flush=True)
pathlib.Path('closure_summary60.json').write_text(json.dumps(summary,indent=2)+'\n')
with open('closure_merged60.csv','w') as f:
    w=csv.DictWriter(f,fieldnames=list(next(iter(received.values()))));w.writeheader();w.writerows(received[t] for t in sorted(received))
# Keep all unresolved rows even when not all projections close.
with open('closure_pending60.csv','w') as f:
    w=csv.DictWriter(f,fieldnames=list(next(iter(received.values()))));w.writeheader();w.writerows(received[t] for t in sorted(received) if received[t]['result']!='EXCLUDED')
# Formal audit of labels and EXCLUDED flags. Arithmetic validity of bulk C++ comparisons is separate.
if all_excluded:
    with open('ClosureCoverage60.lean','w') as f:
        f.write('import Alternate60\nnamespace Stage60\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
        f.write('def finalAffine60 : List (∀ _ : Nat, Nat) := []\n' if False else '')
        f.write('def finalRows60 : List (Nat × Nat × Nat × Nat × Nat) := [\n')
        f.write(',\n'.join(f'  ({r["u"]},{expected[t][0]},{r["A"]},{r["z"]},{r["S"]})' for t,r in sorted(received.items())))
        f.write(']\n')
        f.write('def expectedFinal60 : List (Nat × Nat × Nat × Nat) := remaining17.flatMap (fun p => ([23,29] ++ (if p.A==1441440 then [31] else [])).flatMap (fun k => (List.range k).map (fun i => (p.u,k,p.A,p.z+i*(8648640/p.A)))))\n')
        f.write('theorem finalCoverage60 : finalRows60.length=956 ∧ expectedFinal60.length=956 ∧ (finalRows60.map (fun r => (r.1,r.2.1,r.2.2.1,r.2.2.2.1))).eraseDups.length=956 ∧ expectedFinal60.all (fun r => finalRows60.any (fun s => s.1==r.1 && s.2.1==r.2.1 && s.2.2.1==r.2.2.1 && s.2.2.2.1==r.2.2.2))=true ∧ finalRows60.all (fun r => r.2.2.2.2.gcd r.2.2.1==1 && r.2.2.2.2%(8648640*r.2.1/r.2.2.1)==r.2.2.2.1)=true := by native_decide\n')
        f.write('#print axioms Stage60.finalCoverage60\nend Stage60\n')
