from pathlib import Path
import csv,collections
K=lambda r:tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
D={l.split()[0].removesuffix('.lean')for l in open('round13_status54.txt')if l.split()[1]=='0'}
R=list(csv.DictReader(open('Round13_54.csv')));reqs={r['batch']:(int(r['req']),r['proof'])for r in csv.DictReader(open('round13_requirements54.csv'))}
direct=[r for r in R if r['batch']in D]
links=[r for w in (0,1)for r in csv.DictReader(open(f'chosen{w}_54.csv'))]
assert len(direct)+len(links)==5500
assert len({K(r)for r in direct+links})==5500
files=sorted(Path('.').glob('Reduced[01]_*.lean'))
# Direct independently checked subset.
with open('Direct13_54.lean','w')as f:
 f.write('import Round13Core54\n')
 for name in sorted(D):f.write(f'import {name}\n')
 f.write('namespace Stage54\nopen Stage51 Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 for name in sorted(D):
  req,proof=reqs[name]
  f.write(f'theorem cSpec{name} : r13Checked ⟨{name}.spec,{req},{name}.cases⟩=true := {name}.{proof}\n')
 f.write('def direct13Bundles : List R13Bundle := ['+','.join(f'⟨{name}.spec,{reqs[name][0]},{name}.cases⟩'for name in sorted(D))+']\n')
 f.write('theorem direct13Checked : direct13Bundles.all r13Checked=true := by\n  simp only [direct13Bundles,List.all_cons,List.all_nil,'+','.join(f'cSpec{name}'for name in sorted(D))+',Bool.and_self]\n')
 f.write(f'''def direct13Cases : List Case := direct13Bundles.flatMap R13Bundle.cases
def direct13Labels : Std.HashSet Stage50.Chart := Std.HashSet.ofList (direct13Cases.map round13Chart)
theorem direct13Count : direct13Cases.length={len(direct)} ∧ direct13Labels.size={len(direct)} := by native_decide
theorem direct13ReqAudit : direct13Bundles.all (fun b => b.cases.all (fun c => b.req==8 || b.req==req54 c.A))=true := by native_decide
theorem direct13PlanAudit : direct13Bundles.all (fun b => planAudit13 b.spec)=true := by native_decide
theorem noDirect13 (good : Stage50.Chart → Prop)
    (hlocal : ∀ b∈direct13Bundles, ∀ c∈b.cases, good (round13Chart c) → R13Compatible b c)
    (q : Stage50.Chart) (hm : direct13Labels.contains q=true) : ¬good q := by
  intro hg
  have hm' : q∈(direct13Cases.map round13Chart) := List.contains_iff_mem.mp (by simpa only [direct13Labels,Std.HashSet.contains_ofList] using hm)
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm'
  obtain ⟨b,hb,hbc⟩ := List.mem_flatMap.mp hc
  have hg' : good (round13Chart c) := by rw [he]; exact hg
  obtain ⟨J,E,hC⟩ := hlocal b hb c hbc hg'
  have hc' := List.all_eq_true.mp direct13Checked b hb
  have hcheck := List.all_eq_true.mp hc' c hbc
  exact excludedDenseSound (buildRaw b.spec) b.req 128 c hcheck J E hC
end Stage54
#print axioms Stage54.direct13Checked
#print axioms Stage54.direct13Count
#print axioms Stage54.direct13ReqAudit
#print axioms Stage54.direct13PlanAudit
#print axioms Stage54.noDirect13
''')
# Compact data for the exact projection map, split to avoid huge terms.
def linkstr(r):
 return '(⟨'+','.join(str(r[x])for x in ['u','M','A','z','S'])+'⟩,⟨'+','.join(str(r[x])for x in ['u','n','Ap','zp','Sp'])+'⟩)'
with open('Links13_54.lean','w')as f:
 f.write('import Projection52\nimport Compose50\nnamespace Stage54\nopen Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 for j in range(0,len(links),200):
  f.write(f'def links13Part{j//200:02d} : List (Chart × Chart) := [\n'+',\n'.join(linkstr(r)for r in links[j:j+200])+']\n')
 f.write('def links13_54 : List (Chart × Chart) := '+' ++ '.join(f'links13Part{j//200:02d}'for j in range(0,len(links),200))+'\n')
 f.write(f'''theorem linkCount13 : links13_54.length={len(links)} := by native_decide
theorem linksValid13 : links13_54.all (fun (p,q) => validProjection p q)=true := by native_decide
end Stage54
#print axioms Stage54.linkCount13
#print axioms Stage54.linksValid13
''')
blocks=[files[i:i+15]for i in range(0,len(files),15)]
for j,items in enumerate(blocks):
 with open(f'ReducedPart{j:02d}_54.lean','w')as f:
  f.write('import ReducedCore54\n')
  for p in items:f.write('import '+p.stem+'\n')
  f.write('namespace Stage54\nopen Stage51 Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
  f.write(f'def reducedPart{j:02d} : List ReducedBundle54 := ['+','.join(f'{p.stem}.bundle'for p in items)+']\n')
  f.write(f'theorem reducedPartOK{j:02d} : reducedPart{j:02d}.all reducedChecked54=true := by\n  simp only [reducedPart{j:02d},List.all_cons,List.all_nil,'+','.join(f'{p.stem}.checkedBundle'for p in items)+',Bool.and_self]\n')
  f.write(f'end Stage54\n#print axioms Stage54.reducedPartOK{j:02d}\n')
with open('Combined13_54.lean','w')as f:
 f.write('import Direct13_54\nimport Links13_54\nimport Grouped52\n')
 for j in range(len(blocks)):f.write(f'import ReducedPart{j:02d}_54\n')
 f.write('namespace Stage54\nopen Stage51 Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 f.write('def reducedBundles13 : List ReducedBundle54 := '+' ++ '.join(f'reducedPart{j:02d}'for j in range(len(blocks)))+'\n')
 f.write('theorem allReducedChecks13 : reducedBundles13.all reducedChecked54=true := by\n  simp only [reducedBundles13,List.all_append,'+','.join(f'reducedPartOK{j:02d}'for j in range(len(blocks)))+',Bool.and_self]\n')
 f.write('''def reducedLabels13 : List Stage50.Chart :=
  reducedBundles13.flatMap fun b => b.cases.map (reducedChart54 b)
def reducedSet13 : Std.HashSet Stage50.Chart := Std.HashSet.ofList reducedLabels13
def linkedLabels13 : Std.HashSet Stage50.Chart := Std.HashSet.ofList (links13_54.map (fun r => tup r.1))
def expected13Set : Std.HashSet Stage50.Chart :=
  Std.HashSet.ofList (((Stage50.r13.zip (Stage50.bits Stage50.f13)).filter (fun x => !x.2)).map Prod.fst)
def combinedLabels13 : List Stage50.Chart := (direct13Cases.map round13Chart)++(links13_54.map (fun r => tup r.1))
theorem allLinksTargets13 : links13_54.all (fun r => reducedSet13.contains (tup r.2))=true := by native_decide
theorem completeCover13 : (Stage50.r13.zip (Stage50.bits Stage50.f13)).all (fun (q,b) =>
    b || direct13Labels.contains q || linkedLabels13.contains q)=true := by native_decide
theorem combinedSubset13 : combinedLabels13.all (fun q => expected13Set.contains q)=true := by native_decide
theorem combinedCount13 : combinedLabels13.length=5500 ∧ (Std.HashSet.ofList combinedLabels13).size=5500 := by native_decide
theorem reducedAllAudits13 : reducedBundles13.all reducedPlanAudit54=true := by native_decide
theorem noReduced13 (good : Stage50.Chart → Prop)
    (hlocal : ∀ b∈reducedBundles13, ∀ c∈b.cases, good (reducedChart54 b c) → ReducedCompatible54 b.spec c)
    (q : Stage50.Chart) (hm : reducedSet13.contains q=true) : ¬good q := by
  intro hg
  have hm' : q∈reducedLabels13 := List.contains_iff_mem.mp (by simpa only [reducedSet13,Std.HashSet.contains_ofList] using hm)
  obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp hm'
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hb'
  have hg' : good (reducedChart54 b c) := by rw [he]; exact hg
  exact checkAnySound54 b.spec c (List.all_eq_true.mp (List.all_eq_true.mp allReducedChecks13 b hb) c hc) (hlocal b hb c hc hg')
theorem round13RejectsCombined (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocalD : ∀ b∈direct13Bundles, ∀ c∈b.cases, good (round13Chart c) → R13Compatible b c)
    (hlocalR : ∀ b∈reducedBundles13, ∀ c∈b.cases, good (reducedChart54 b c) → ReducedCompatible54 b.spec c) :
    Stage50.Rejects good Stage50.r13 Stage50.f13 := by
  intro q hq hg
  have H := List.all_eq_true.mp completeCover13 (q,false) hq
  have hd : direct13Labels.contains q=true ∨ linkedLabels13.contains q=true := by
    simpa [Bool.or_eq_true] using H
  rcases hd with hd|hr
  · exact noDirect13 good hlocalD q hd hg
  · have hm : q∈links13_54.map (fun r => tup r.1) := List.contains_iff_mem.mp (by simpa only [linkedLabels13,Std.HashSet.contains_ofList] using hr)
    obtain ⟨r,hr',he⟩ := List.mem_map.mp hm
    have hv := List.all_eq_true.mp linksValid13 r hr'
    have hred := List.all_eq_true.mp allLinksTargets13 r hr'
    have hgood : good (tup r.1) := by rw [he]; exact hg
    exact noReduced13 good hlocalR _ hred (hproj _ _ hv hgood)
end Stage54
#print axioms Stage54.allReducedChecks13
#print axioms Stage54.allLinksTargets13
#print axioms Stage54.completeCover13
#print axioms Stage54.combinedSubset13
#print axioms Stage54.combinedCount13
#print axioms Stage54.reducedAllAudits13
#print axioms Stage54.noReduced13
#print axioms Stage54.round13RejectsCombined
''')
print('direct',len(direct),'links',len(links),'reduced batches',len(files),'parts',len(blocks))
