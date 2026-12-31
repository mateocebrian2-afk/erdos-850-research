from pathlib import Path
import csv
# Round11 partitions only refer to successful independent batch theorems.
for i in range(0,106,10):
 j=i//10; ids=list(range(i,min(i+10,106)))
 with open(f'Round11Part{j:02d}.lean','w')as f:
  for a in ids:f.write(f'import Round{a:03d}\n')
  f.write('namespace Stage54\nopen Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
  f.write(f'def r11Part{j:02d} : List Case := '+' ++ '.join(f'casesRound{a:03d}'for a in ids)+'\n')
  f.write(f'theorem r11PartOK{j:02d} : r11Part{j:02d}.all (excluded (makeFields roundPlan) 8)=true := by\n  simp only [r11Part{j:02d},List.all_append,'+','.join(f'checkRound{a:03d}'for a in ids)+',Bool.and_self]\n')
  f.write(f'end Stage54\n#print axioms Stage54.r11PartOK{j:02d}\n')
with open('Round11_54.lean','w')as f:
 f.write('import Compose50\nimport Sound51\n')
 for j in range(11):f.write(f'import Round11Part{j:02d}\n')
 f.write('namespace Stage54\nopen Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 f.write('def r11Cases : List Case := '+' ++ '.join(f'r11Part{j:02d}'for j in range(11))+'\n')
 f.write('theorem allRound11Checks : r11Cases.all (excluded (makeFields roundPlan) 8)=true := by\n  simp only [r11Cases,List.all_append,'+','.join(f'r11PartOK{j:02d}'for j in range(11))+',Bool.and_self]\n')
 f.write('''def round11Chart (c : Case) : Stage50.Chart := (c.u,665280,c.A,c.S%(665280/c.A))
def labels11 : Std.HashSet Stage50.Chart := Std.HashSet.ofList (r11Cases.map round11Chart)
def expected11 : Std.HashSet Stage50.Chart :=
  Std.HashSet.ofList (((Stage50.r11.zip (Stage50.bits Stage50.f11)).filter (fun x => !x.2)).map Prod.fst)
theorem round11Counts : r11Cases.length=42037 ∧ labels11.size=42037 ∧ expected11.size=42037 := by native_decide
theorem round11Cover : (Stage50.r11.zip (Stage50.bits Stage50.f11)).all (fun (q,b) => b || labels11.contains q)=true := by native_decide
theorem round11Subset : r11Cases.all (fun c => expected11.contains (round11Chart c))=true := by native_decide
theorem round11Representatives : r11Cases.all (fun c => validCase c && 665280%c.A==0)=true := by native_decide
theorem round11RejectsFromChecks (good : Stage50.Chart → Prop)
    (hlocal : ∀ c∈r11Cases, good (round11Chart c) →
      ∃ J E, Compatible c 8 (prepare c (makeFields roundPlan)) 1 J E) :
    Stage50.Rejects good Stage50.r11 Stage50.f11 := by
  intro q hq hg
  have H := List.all_eq_true.mp round11Cover (q,false) hq
  have hm : labels11.contains q=true := by simpa using H
  have hm' : q∈(r11Cases.map round11Chart) := List.contains_iff_mem.mp (by simpa only [labels11,Std.HashSet.contains_ofList] using hm)
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm'
  have hg' : good (round11Chart c) := by rw [he]; exact hg
  obtain ⟨J,E,hC⟩ := hlocal c hc hg'
  exact exclusionSound (makeFields roundPlan) 8 c (List.all_eq_true.mp allRound11Checks c hc) J E hC
end Stage54
#print axioms Stage54.allRound11Checks
#print axioms Stage54.round11Counts
#print axioms Stage54.round11Cover
#print axioms Stage54.round11Subset
#print axioms Stage54.round11Representatives
#print axioms Stage54.round11RejectsFromChecks
''')
# Compact specifications only: never eagerly materialize RawPlan within a list.
files=sorted(Path('.').glob('Round13Batch*.lean'))
N=len(files)
reqs={r['batch']:(int(r['req']),r['proof'])for r in csv.DictReader(open('round13_requirements54.csv'))}
with open('Round13Core54.lean','w')as f:
 f.write('''import Dense53
import Plans51
import Compose50
import Dyadic54
namespace Stage54
open Stage51 Stage52
structure R13Bundle where
  spec : Specs
  req : Nat
  cases : List Case
def r13Checked (b : R13Bundle) : Bool := b.cases.all (excludedDense (buildRaw b.spec) b.req 128)
def round13Chart (c : Case) : Stage50.Chart := (c.u,8648640,c.A,c.S%(8648640/c.A))
def R13Compatible (b : R13Bundle) (c : Case) : Prop :=
  ∃ J E, let prep := prepareHybrid c (buildRaw b.spec)
    Stage52.Compatible c b.req (evaluate c prep.1) prep.2 1 J E
def planAudit13 (s : Specs) : Bool :=
  let (m,ok) := s.foldl (fun (n,b) (k,ls) =>
    (n*k,b && k>0 && ls.all (fun (l,g) => l>3 && l<100000000 && g>1 && g<l &&
      (n*k)%(l-1)==0 && n%(l-1)!=0))) (1,true)
  ok && m==8648640
end Stage54
''')
blocks=[files[i:i+15]for i in range(0,N,15)]
for j,items in enumerate(blocks):
 with open(f'Round13Part{j:02d}.lean','w')as f:
  f.write('import Round13Core54\n')
  for p in items:f.write('import '+p.stem+'\n')
  f.write('namespace Stage54\nopen Stage51 Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
  for p in items:
   n=p.stem
   f.write(f'theorem specChecked{n} : r13Checked ⟨{n}.spec,{reqs[n][0]},{n}.cases⟩=true := {n}.{reqs[n][1]}\n')
  f.write(f'def r13Part{j:02d} : List R13Bundle := ['+','.join(f'⟨{p.stem}.spec,{reqs[p.stem][0]},{p.stem}.cases⟩'for p in items)+']\n')
  f.write(f'theorem r13PartOK{j:02d} : r13Part{j:02d}.all r13Checked=true := by\n  simp only [r13Part{j:02d},List.all_cons,List.all_nil,'+','.join(f'specChecked{p.stem}'for p in items)+',Bool.and_self]\n')
  f.write(f'end Stage54\n#print axioms Stage54.r13PartOK{j:02d}\n')
with open('Round13_54.lean','w')as f:
 for j in range(len(blocks)):f.write(f'import Round13Part{j:02d}\n')
 f.write('namespace Stage54\nopen Stage51 Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 f.write('def r13Bundles : List R13Bundle := '+' ++ '.join(f'r13Part{j:02d}'for j in range(len(blocks)))+'\n')
 f.write('theorem allRound13Checks : r13Bundles.all r13Checked=true := by\n  simp only [r13Bundles,List.all_append,'+','.join(f'r13PartOK{j:02d}'for j in range(len(blocks)))+',Bool.and_self]\n')
 f.write('''def r13Cases : List Case := r13Bundles.flatMap R13Bundle.cases
def labels13 : Std.HashSet Stage50.Chart := Std.HashSet.ofList (r13Cases.map round13Chart)
def expected13 : Std.HashSet Stage50.Chart :=
  Std.HashSet.ofList (((Stage50.r13.zip (Stage50.bits Stage50.f13)).filter (fun x => !x.2)).map Prod.fst)
theorem round13Counts : r13Cases.length=5500 ∧ labels13.size=5500 ∧ expected13.size=5500 := by native_decide
theorem round13Cover : (Stage50.r13.zip (Stage50.bits Stage50.f13)).all (fun (q,b) => b || labels13.contains q)=true := by native_decide
theorem round13Subset : r13Cases.all (fun c => expected13.contains (round13Chart c))=true := by native_decide
theorem round13Representatives : r13Cases.all (fun c => validCase c && 8648640%c.A==0)=true := by native_decide
theorem round13ReqAudit : r13Bundles.all (fun b => b.cases.all (fun c => b.req==8 || b.req==req54 c.A))=true := by native_decide
theorem allPlanAudits13 : r13Bundles.all (fun b => planAudit13 b.spec)=true := by native_decide
theorem round13RejectsFromChecks (good : Stage50.Chart → Prop)
    (hlocal : ∀ b∈r13Bundles, ∀ c∈b.cases, good (round13Chart c) → R13Compatible b c) :
    Stage50.Rejects good Stage50.r13 Stage50.f13 := by
  intro q hq hg
  have H := List.all_eq_true.mp round13Cover (q,false) hq
  have hm : labels13.contains q=true := by simpa using H
  have hm' : q∈(r13Cases.map round13Chart) := List.contains_iff_mem.mp (by simpa only [labels13,Std.HashSet.contains_ofList] using hm)
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm'
  obtain ⟨b,hb,hbc⟩ := List.mem_flatMap.mp hc
  have hg' : good (round13Chart c) := by rw [he]; exact hg
  obtain ⟨J,E,hC⟩ := hlocal b hb c hbc hg'
  have hc' := List.all_eq_true.mp allRound13Checks b hb
  have hcheck := List.all_eq_true.mp hc' c hbc
  exact excludedDenseSound (buildRaw b.spec) b.req 128 c hcheck J E hC
end Stage54
#print axioms Stage54.allRound13Checks
#print axioms Stage54.round13Counts
#print axioms Stage54.round13Cover
#print axioms Stage54.round13Subset
#print axioms Stage54.round13Representatives
#print axioms Stage54.round13ReqAudit
#print axioms Stage54.allPlanAudits13
#print axioms Stage54.round13RejectsFromChecks
''')
