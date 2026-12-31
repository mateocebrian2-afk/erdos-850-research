from pathlib import Path
old=[0,7,10,11,12,13,14,15]
new=[i for i in range(16) if i not in old]
p=['import Cierre34','import CheckParams34','import CheckCorners34','import Adapter3335','import Adapter3435']
p+=['import Cached33_%02d'%i for i in range(10)]
p+=['import Cache3335']
p+=['import Rapid34_%02d'%i for i in new]
p+=['import Check%02d34'%i for i in old]
p += ['namespace Cubic850.N32.Corners33','set_option maxHeartbeats 1500000',
'''theorem all_total35 : ∀ i : Fin 10, ∀ r v : Fin 2, total i (rval r) (tval i v) ≤
    71.1039+1.209*(rval r-11.69) := by
  intro i r v
  fin_cases i''']
p += [f"  · exact (total_cached {i} r v).trans (cachedCheck{i:02} r v)" for i in range(10)]
p += ['end Cubic850.N32.Corners33','namespace Cubic850.N32.Corners34','set_option maxHeartbeats 1500000',
'''theorem all_total35 : ∀ i : Fin 16, ∀ r v : Fin 2, total i (rval i r) (tval i v) ≤
    71.10405+1.209*(rval i r-11.69) := by
  intro i r v
  fin_cases i''']
for i in range(16):
 if i in old:
  p += [f"  · exact (total_le {i} (rval {i} r) (tval {i} v)).trans (check{i:02} r v)"]
 else:
  p += [f"  · exact (total_rapid {i} r v).trans (rapidCheck{i:02} r v)"]
p += ['end Cubic850.N32.Corners34','namespace Cubic850.N35',
'''/-- Unconditional exclusion of the descending u=15 hypothesis, using only
the original arithmetic predicate and checked finite certificate families.
This theorem is specific to the descending u=15 branch, not the entire
Erdos problem 850. -/
theorem exclusion15 {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 15) : False :=
  N32.Corners34.exclusion15_from_checks N32.Corners33.all_total35
    N32.Corners34.valid_params N32.Corners34.all_total35 sol
end Cubic850.N35
#print axioms Cubic850.N32.Corners33.all_total35
#print axioms Cubic850.N32.Corners34.all_total35
#print axioms Cubic850.N35.exclusion15''']
Path('Final35.lean').write_text('\n'.join(p)+'\n')
