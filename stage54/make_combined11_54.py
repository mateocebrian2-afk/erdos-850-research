from pathlib import Path
import csv
D=sorted(int(p.split('.')[0][-3:])for p in Path('round11_direct_snapshot54.txt').read_text().splitlines())
N=sum(37 if i==105 else 400 for i in D)
links=list(csv.DictReader(open('alt11_links54.csv')));assert N+len(links)==42037
# Only the snapshot's genuinely completed direct batches count.
B=[D[i:i+10]for i in range(0,len(D),10)]
for j,ids in enumerate(B):
 with open(f'Alt11DirectPart{j:02d}.lean','w')as f:
  for i in ids:f.write(f'import Round{i:03d}\n')
  f.write('namespace Stage54\nopen Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
  f.write(f'def alt11DirectPart{j:02d} : List Case := '+' ++ '.join(f'casesRound{i:03d}'for i in ids)+'\n')
  f.write(f'theorem alt11DirectPartOK{j:02d} : alt11DirectPart{j:02d}.all (excluded (makeFields roundPlan) 8)=true := by\n  simp only [alt11DirectPart{j:02d},List.all_append,'+','.join(f'checkRound{i:03d}'for i in ids)+',Bool.and_self]\n')
  f.write(f'end Stage54\n#print axioms Stage54.alt11DirectPartOK{j:02d}\n')
with open('Direct11_54.lean','w')as f:
 f.write('import Compose50\nimport Sound51\n')
 for j in range(len(B)):f.write(f'import Alt11DirectPart{j:02d}\n')
 f.write('namespace Stage54\nopen Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 f.write('def direct11Cases : List Case := '+' ++ '.join(f'alt11DirectPart{j:02d}'for j in range(len(B)))+'\n')
 f.write('theorem direct11Checked : direct11Cases.all (excluded (makeFields roundPlan) 8)=true := by\n  simp only [direct11Cases,List.all_append,'+','.join(f'alt11DirectPartOK{j:02d}'for j in range(len(B)))+',Bool.and_self]\n')
 f.write(f'''def round11Chart (c : Case) : Stage50.Chart := (c.u,665280,c.A,c.S%(665280/c.A))
def direct11Labels : Std.HashSet Stage50.Chart := Std.HashSet.ofList (direct11Cases.map round11Chart)
theorem direct11Count : direct11Cases.length={N} ∧ direct11Labels.size={N} := by native_decide
theorem noDirect11 (good : Stage50.Chart → Prop)
    (hlocal : ∀ c∈direct11Cases, good (round11Chart c) →
      ∃ J E, Compatible c 8 (prepare c (makeFields roundPlan)) 1 J E)
    (q : Stage50.Chart) (hm : direct11Labels.contains q=true) : ¬good q := by
  intro hg
  have hm' : q∈(direct11Cases.map round11Chart) := List.contains_iff_mem.mp (by simpa only [direct11Labels,Std.HashSet.contains_ofList] using hm)
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm'
  have hg' : good (round11Chart c) := by rw [he]; exact hg
  obtain ⟨J,E,hC⟩ := hlocal c hc hg'
  exact exclusionSound (makeFields roundPlan) 8 c (List.all_eq_true.mp direct11Checked c hc) J E hC
end Stage54
#print axioms Stage54.direct11Checked
#print axioms Stage54.direct11Count
#print axioms Stage54.noDirect11
''')
def linkstr(r):
 return '(⟨'+','.join(str(r[x])for x in ['u','M','A','z','S'])+'⟩,⟨'+','.join(str(r[x])for x in ['u','n','Ap','zp','Sp'])+'⟩)'
with open('Links11_54.lean','w')as f:
 f.write('import Projection52\nimport Compose50\nnamespace Stage54\nopen Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 for j in range(0,len(links),200):
  f.write(f'def links11Part{j//200:02d} : List (Chart × Chart) := [\n'+',\n'.join(linkstr(r)for r in links[j:j+200])+']\n')
 f.write('def links11_54 : List (Chart × Chart) := '+' ++ '.join(f'links11Part{j//200:02d}'for j in range(0,len(links),200))+'\n')
 f.write(f'''theorem linkCount11 : links11_54.length={len(links)} := by native_decide
theorem linksValid11 : links11_54.all (fun (p,q) => validProjection p q)=true := by native_decide
end Stage54
#print axioms Stage54.linkCount11
#print axioms Stage54.linksValid11
''')
files=sorted(Path('.').glob('Alt11_[0-9][0-9][0-9].lean'))
blocks=[files[i:i+15]for i in range(0,len(files),15)]
for j,items in enumerate(blocks):
 with open(f'Alt11Part{j:02d}_54.lean','w')as f:
  f.write('import ReducedCore54\n')
  for p in items:f.write('import '+p.stem+'\n')
  f.write('namespace Stage54\nopen Stage51 Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
  f.write(f'def alt11Part{j:02d} : List ReducedBundle54 := ['+','.join(f'{p.stem}.bundle'for p in items)+']\n')
  f.write(f'theorem alt11PartOK{j:02d} : alt11Part{j:02d}.all reducedChecked54=true := by\n  simp only [alt11Part{j:02d},List.all_cons,List.all_nil,'+','.join(f'{p.stem}.checkedBundle'for p in items)+',Bool.and_self]\n')
  f.write(f'end Stage54\n#print axioms Stage54.alt11PartOK{j:02d}\n')
# Reuse the proven universal shape of the ×13 aggregate, with exact ×11 labels.
src=Path('Combined13_54.lean').read_text()
body=src[src.index('namespace Stage54'):]
body=body.replace('13','11').replace('reducedPart','alt11Part').replace('ReducedCompatible54','ReducedCompatible54').replace('5500','42037')
body=body.replace('def reducedBundles11 : List ReducedBundle54 := '+' ++ '.join(f'alt11Part{j:02d}'for j in range(8)),'def reducedBundles11 : List ReducedBundle54 := '+' ++ '.join(f'alt11Part{j:02d}'for j in range(len(blocks))))
# Rewrite the aggregate all proof for this number of partitions.
a=body.index('theorem allReducedChecks11');b=body.index('def reducedLabels11',a)
body=body[:a]+'theorem allReducedChecks11 : reducedBundles11.all reducedChecked54=true := by\n  simp only [reducedBundles11,List.all_append,'+','.join(f'alt11PartOK{j:02d}'for j in range(len(blocks)))+',Bool.and_self]\n'+body[b:]
body=body.replace('(hlocalD : ∀ b∈direct11Bundles, ∀ c∈b.cases, good (round11Chart c) → R11Compatible b c)','(hlocalD : ∀ c∈direct11Cases, good (round11Chart c) →\n      ∃ J E, Stage51.Compatible c 8 (Stage51.prepare c (Stage51.makeFields Stage51.roundPlan)) 1 J E)')
Path('Combined11_54.lean').write_text('import Direct11_54\nimport Links11_54\nimport Grouped52\n'+''.join(f'import Alt11Part{j:02d}_54\n'for j in range(len(blocks)))+body)
print('direct',N,'links',len(links),'alt batches',len(files),'parts',len(blocks))
