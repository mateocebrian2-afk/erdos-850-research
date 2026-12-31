"""Extract exact label + Case + index of the certified spec; no checker results used."""
from pathlib import Path
import re,ast,math,hashlib
root=Path(__file__).resolve().parent.parent
manifest={}
for line in (root/"stage55/scope_manifest55.tsv").read_text().splitlines()[1:]:
 f,d,m,i,sha=line.split("\t");manifest[(f,d)]=(int(m),int(i),sha)
rows=[]
for k in (17,19,23,29):
 files=[root/f"stage53/Certified29Part{i}.lean" for i in range(5)] if k==29 else [root/f"stage53/Certified{k}_53.lean"]
 for p in files:
  for q,mod,kind,cm in re.findall(r'⟨(\([0-9,]+\)),(Native(?:Group|Grow)\d+)\.(raw0|spec0),(Native(?:Group|Grow)\d+)\.c0⟩',p.read_text()):
   assert mod==cm
   raw=(root/f"stage53/{mod}.lean").read_text()
   lit=re.search(r'^def spec0 : Specs := (.+)$',raw,re.M).group(1)
   c=re.search(r'^def c0 : Case := ⟨([0-9,]+)⟩',raw,re.M).group(1)
   m,i,sha=manifest[(mod,'spec0')]
   assert hashlib.sha256(lit.encode()).hexdigest()==sha and math.prod(n for n,ls in ast.literal_eval(lit))==m
   assert ast.literal_eval(q)[1]==m
   rows.append((k,q,mod,i,c,sha))
out=['import ScopeRow56','namespace Stage56','open Stage51 Stage52 Stage53 Stage54 Stage55',
 'set_option maxHeartbeats 0','set_option maxRecDepth 1000000',
 'def scopeRowData56 : List (Nat × Stage50.Chart × Nat × Case) := [']
out.extend(f'({k},{q},{i},⟨{c}⟩),' for k,q,_,i,c,_ in rows)
out[-1]=out[-1][:-1]+']'
out += [
'def scopeRowAudit56 (r : Nat × Stage50.Chart × Nat × Case) : Bool :=',
'  match scopeSpecs55[r.2.2.1]? with',
'  | none => false',
'  | some (M,rs) => M==Stage50.m r.2.1 && rowAudit56 r.2.1 rs r.2.2.2',
'theorem scopeRowDataCount56 : scopeRowData56.length='+str(len(rows))+' := by native_decide',
'theorem scopeRowDataAudit56 : scopeRowData56.all scopeRowAudit56=true := by native_decide',
'theorem scopeRowDataCompatible56 (s : Input55) (r : Nat × Stage50.Chart × Nat × Case)',
'    (hr : r∈scopeRowData56) (h : Normalized54 s.B s.D s.u r.2.1) :',
'    ∃ rs : Specs, scopeSpecs55[r.2.2.1]?=some (Stage50.m r.2.1,rs) ∧',
'      ∃ J E, let prep := prepareHybrid r.2.2.2 (buildRaw rs)',
'        Stage52.Compatible r.2.2.2 64 (evaluate r.2.2.2 prep.1) prep.2 1 J E := by',
'  have H := List.all_eq_true.mp scopeRowDataAudit56 r hr',
'  cases he : scopeSpecs55[r.2.2.1]? with',
'  | none => simp [scopeRowAudit56,he] at H',
'  | some p =>',
'    rcases p with ⟨M,rs⟩',
'    simp only [scopeRowAudit56,he,Bool.and_eq_true,beq_iff_eq] at H',
'    exact ⟨rs,by rw [←H.1],rowCompatible56 s r.2.1 rs r.2.2.2 H.2 h⟩',
'end Stage56','#print axioms Stage56.scopeRowDataAudit56','#print axioms Stage56.scopeRowDataCompatible56']
(root/"stage56/ScopeRowData56.lean").write_text("\n".join(out)+"\n")
(root/"stage56/scope_rows56.tsv").write_text("scope\tlabel\tmodule\tindex\tcase\tspec_sha256\n"+"\n".join("\t".join(map(str,row)) for row in rows)+"\n")
print(len(rows),"rows")
