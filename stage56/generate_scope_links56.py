"""Generate exact links to existing certificate declarations, not copied plans."""
from pathlib import Path
import re
root=Path(__file__).resolve().parent.parent
for k in (17,19,23,29):
    if k==29:
        files=[root/f"stage53/Certified29Part{i}.lean" for i in range(5)]
    else:
        files=[root/f"stage53/Certified{k}_53.lean"]
    rows=[]
    for p in files:
        text=p.read_text()
        # The exact list of existing declarations, referencing rather than copying the plans.
        for q,mod,kind,cm in re.findall(r'⟨(\([0-9,]+\)),(Native(?:Group|Grow)\d+)\.(raw0|spec0),(Native(?:Group|Grow)\d+)\.c0⟩',text):
            assert mod==cm
            rows.append(f"({q},{mod}.spec0,{mod}.c0)")
    imp=f"Certified{k}_53"
    ty="Entry" if k==17 else "SpecScopeEntry" if k==29 else "ScopeEntry"
    convert="rowRaw17_56" if k==17 else "rowSpec56" if k==29 else "rowRawScope56"
    compat="EntryCompatible" if k==17 else "localCompatibleSpec" if k==29 else "localCompatible"
    extra="def rowRaw17_56 (r : Row56) : Stage53.Entry := ⟨r.1,buildRaw r.2.1,r.2.2⟩\n" if k==17 else ""
    src=f"""import ScopeRow56
import {imp}
namespace Stage56
open Stage51 Stage52 Stage53 Stage54 Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
{extra}def rows{k}_56 : List Row56 := [
"""+",\n".join(rows)+f"""]
theorem rows{k}Count56 : rows{k}_56.length={len(rows)} := by native_decide
theorem rows{k}Exact56 : rows{k}_56.map {convert}=entries{k} := by rfl
theorem rows{k}Audit56 : rows{k}_56.all (fun r => rowAudit56 r.1 r.2.1 r.2.2)=true := by native_decide
theorem local{k}Arithmetic56 (s : Input55) (e : {ty}) (he : e∈entries{k})
    (h : Normalized54 s.B s.D s.u e.label) : {compat} e := by
  rw [←rows{k}Exact56] at he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact rowCompatible56 s r.1 r.2.1 r.2.2 (List.all_eq_true.mp rows{k}Audit56 r hr) h
end Stage56
#print axioms Stage56.rows{k}Exact56
#print axioms Stage56.rows{k}Audit56
#print axioms Stage56.local{k}Arithmetic56
"""
    (root/f"stage56/Scope{k}Bridge56.lean").write_text(src)
    print(k,len(rows))
