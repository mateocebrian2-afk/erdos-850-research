"""Generate exact finite checks from smallt36.json. The proof does not
trust SymPy's factorization/prime test: each identity, size/gcd and modular
order certificate is checked in Lean."""
import json
from pathlib import Path
data=json.loads(Path('smallt36.json').read_text())
s=['import TMin34','namespace Cubic850.N36','open Nat','set_option maxHeartbeats 1500000','set_option exponentiation.threshold 1024','']
for entry in data:
    t=entry['t']; n=t-9; cs=entry['cs']
    s.append(f'def factors{t} : List ℕ := {str([v["v"] for v in cs])}')
    s.extend([f'theorem exclude{t} {{p : ℕ}} (hp : p.Prime) (hpB : 100000000<p) :',f'    ¬ p^5 ∣ 3^{n}-1 := by','  intro h', f'  have hprod : factors{t}.prod = 3^{n}-1 := by native_decide','  rw [←hprod] at h',f'  obtain ⟨x,hx,hxD⟩ := N34.powMember hp hpB factors{t} (by native_decide) (by native_decide) h',f'  simp only [factors{t},List.mem_cons,List.mem_nil_iff,or_false] at hx','  rcases hx with '+'|'.join(['rfl']*len(cs))])
    for c in cs:
        if 'F' not in c: s.append('  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD')
        else:
            s.append(f'  · exact N34.orderNoFifth (Q:={c["v"]}) (F:={c["F"]}) (g:={c["g"]}) {c["fs"]}')
            s.append('      (by decide) (by decide) (by decide) (by native_decide) (by native_decide)')
            s.append('      (by native_decide) (by native_decide) hp hxD')
    s.append('')
base=Path('sieve_template36.txt').read_text()
tlast=data[-1]['t']; tnext=tlast+8
while tnext%3==0: tnext+=8
s.append(base.replace('257',str(tnext)).rstrip())
s.extend(['  by_contra! h','  have H\' : '+' ∨ '.join(f't={e["t"]}' for e in data)+' := by','    obtain ⟨w,hw⟩ := h8','    have hwL : 21≤w := by omega',f'    have hwU : w≤{(tnext-9-1)//8} := by omega','    interval_cases w <;> omega','  rcases H\' with '+'|'.join(['rfl']*len(data))])
for e in data:s.append(f'  · exact exclude{e["t"]} s.hp hp hP')
s.extend(['','end Cubic850.N36',f'#print axioms Cubic850.N36.t_min{tnext}'])
Path('Sieve36.lean').write_text('\n'.join(s)+'\n')
print(tnext)
