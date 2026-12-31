from pathlib import Path
for stage,N in [(33,10),(34,16)]:
 floor='71.1039' if stage==33 else '71.10405'
 for i in range(N):
  RV='rval r' if stage==33 else f'rval {i} r'
  Path(f'Rapid{stage}_{i:02}.lean').write_text(f'''import Adapter{stage}35
namespace Cubic850.N32.Corners{stage}
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem rapidCheck{i:02} : ∀ r v : Fin 2, rapidTotal ({i}:Fin {N}) ({RV}) (tval {i} v) ≤ {floor}+1.209*(({RV})-11.69) := by
  native_decide
end Cubic850.N32.Corners{stage}
#print axioms Cubic850.N32.Corners{stage}.rapidCheck{i:02}
''')
for i in range(10):
 s=Path(f'Rapid33_{i:02}.lean').read_text().replace('import Adapter3335','import Cache3335').replace('rapidTotal','cachedTotal').replace('rapidCheck','cachedCheck')
 Path(f'Cached33_{i:02}.lean').write_text(s)
