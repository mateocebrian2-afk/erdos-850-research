"""Generate lightweight manifest from the exact published Stage54 plan literals.
No rejection certificates are recomputed by this script."""
from pathlib import Path
import ast, re, math, hashlib
base=Path(__file__).resolve().parent.parent
sources=sorted([*base.glob("stage54/Alt11_[0-9][0-9][0-9].lean"),*base.glob("stage54/Reduced[01]_[0-9][0-9][0-9].lean"),*base.glob("stage54/Round13Batch[0-9][0-9][0-9].lean")])
out=["import Spec55","namespace Stage55","open Stage51 Stage52 Stage54","set_option maxHeartbeats 0","set_option maxRecDepth 1000000","/-- Exact specification literals extracted from the published Stage54 modules. -/","def manifest55 : List (String × Nat × Specs) := ["]
records=[]
for p in sources:
    txt=p.read_text()
    spec=re.search(r'^def spec : Specs := (.+)$',txt,re.M).group(1)
    s=ast.literal_eval(spec); m=math.prod(k for k,_ in s)
    period=8648640 if p.name.startswith("Round13Batch") else int(re.search(r'^def bundle : ReducedBundle54 := ⟨(\d+),',txt,re.M).group(1))
    assert m==period,(p,m,period)
    assert math.gcd(m,4096)<=64
    records.append((p.name,m,spec,hashlib.sha256(spec.encode()).hexdigest()))
    out.append(f'("{p.stem}",{m},{spec}),')
out[-1]=out[-1][:-1]+"]"
out+=["theorem manifestCount55 : manifest55.length="+str(len(records))+" := by native_decide",
"theorem manifestAudit55 : manifest55.all (fun (_,M,rs) => M.gcd 4096==64 || M.gcd 4096==32 || M.gcd 4096==16 || M.gcd 4096==8 || M.gcd 4096==4 || M.gcd 4096==2 || M.gcd 4096==1)=true ∧",
"    manifest55.all (fun (_,M,rs) => specAudit55 rs 1 M)=true := by native_decide",
"theorem manifestCompatible55 (s : Input55) (c : Case) (name : String) (M : Nat) (rs : Specs)",
"    (hm : (name,M,rs)∈manifest55) (h : CaseAligned55 s c M) :",
"    ∃ J E, let prep := prepareHybrid c (buildRaw rs)",
"      Stage52.Compatible c 8 (evaluate c prep.1) prep.2 1 J E ∧",
"      Stage52.Compatible c (req54 c.A) (evaluate c prep.1) prep.2 1 J E := by",
"  have hpart := List.all_eq_true.mp manifestAudit55.1 (name,M,rs) hm",
"  simp only [Bool.or_eq_true,beq_iff_eq] at hpart",
"  have hp : M.gcd 4096∣64 := by rcases hpart with ((((((h|h)|h)|h)|h)|h)|h <;> rw [h] <;> decide",
"  exact specCompatible8AndReq55 s c M rs h hp (List.all_eq_true.mp manifestAudit55.2 (name,M,rs) hm)",
"end Stage55","#print axioms Stage55.manifestAudit55","#print axioms Stage55.manifestCompatible55"]
(base/"stage55/Manifest55.lean").write_text("\n".join(out)+"\n")
(base/"stage55/manifest55.tsv").write_text("source\tperiod\tspec_sha256\n"+"\n".join(f"{n}\t{m}\t{sha}" for n,m,_,sha in records)+"\n")
print(len(records), "plans", sorted(set(m for _,m,_,_ in records)))
