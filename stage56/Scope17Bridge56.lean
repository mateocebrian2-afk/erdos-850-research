import ScopeRow56
import Certified17_53
namespace Stage56
open Stage51 Stage52 Stage53 Stage54 Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rowRaw17_56 (r : Row56) : Stage53.Entry := ⟨r.1,buildRaw r.2.1,r.2.2⟩
def rows17_56 : List Row56 := [
((5,12252240,720720,11),NativeGroup000.spec0,NativeGroup000.c0),
((5,12252240,720720,5),NativeGroup001.spec0,NativeGroup001.c0),
((5,12252240,720720,6),NativeGroup002.spec0,NativeGroup002.c0),
((5,12252240,720720,13),NativeGroup003.spec0,NativeGroup003.c0),
((5,12252240,720720,7),NativeGroup004.spec0,NativeGroup004.c0),
((5,12252240,720720,1),NativeGroup005.spec0,NativeGroup005.c0),
((7,12252240,720720,10),NativeGroup006.spec0,NativeGroup006.c0),
((5,12252240,720720,10),NativeGroup007.spec0,NativeGroup007.c0),
((5,12252240,720720,16),NativeGroup008.spec0,NativeGroup008.c0),
((5,12252240,720720,8),NativeGroup009.spec0,NativeGroup009.c0),
((7,12252240,720720,1),NativeGroup010.spec0,NativeGroup010.c0),
((5,12252240,720720,9),NativeGroup011.spec0,NativeGroup011.c0),
((5,12252240,720720,14),NativeGroup012.spec0,NativeGroup012.c0),
((5,12252240,720720,15),NativeGroup013.spec0,NativeGroup013.c0),
((5,12252240,720720,3),NativeGroup014.spec0,NativeGroup014.c0),
((5,12252240,720720,2),NativeGroup015.spec0,NativeGroup015.c0),
((7,12252240,720720,5),NativeGroup016.spec0,NativeGroup016.c0),
((7,12252240,720720,14),NativeGroup017.spec0,NativeGroup017.c0),
((7,12252240,720720,2),NativeGroup018.spec0,NativeGroup018.c0),
((5,12252240,720720,0),NativeGroup019.spec0,NativeGroup019.c0),
((7,12252240,720720,0),NativeGroup020.spec0,NativeGroup020.c0),
((7,12252240,720720,15),NativeGroup021.spec0,NativeGroup021.c0),
((7,12252240,720720,7),NativeGroup022.spec0,NativeGroup022.c0),
((5,12252240,720720,4),NativeGroup023.spec0,NativeGroup023.c0),
((7,12252240,720720,9),NativeGroup024.spec0,NativeGroup024.c0),
((7,12252240,720720,13),NativeGroup025.spec0,NativeGroup025.c0),
((7,12252240,720720,8),NativeGroup026.spec0,NativeGroup026.c0),
((7,12252240,720720,16),NativeGroup027.spec0,NativeGroup027.c0),
((7,12252240,720720,4),NativeGroup028.spec0,NativeGroup028.c0),
((7,12252240,720720,12),NativeGroup029.spec0,NativeGroup029.c0),
((5,12252240,720720,12),NativeGroup030.spec0,NativeGroup030.c0),
((7,12252240,720720,6),NativeGroup031.spec0,NativeGroup031.c0),
((7,12252240,720720,3),NativeGroup032.spec0,NativeGroup032.c0),
((7,12252240,720720,11),NativeGroup033.spec0,NativeGroup033.c0),
((5,147026880,24504480,1),NativeGrow00.spec0,NativeGrow00.c0),
((5,147026880,24504480,5),NativeGrow01.spec0,NativeGrow01.c0),
((7,147026880,24504480,1),NativeGrow02.spec0,NativeGrow02.c0),
((7,147026880,24504480,5),NativeGrow03.spec0,NativeGrow03.c0)]
theorem rows17Count56 : rows17_56.length=38 := by native_decide
theorem rows17Exact56 : rows17_56.map rowRaw17_56=entries17 := by rfl
theorem rows17Audit56 : rows17_56.all (fun r => rowAudit56 r.1 r.2.1 r.2.2)=true := by native_decide
theorem local17Arithmetic56 (s : Input55) (e : Entry) (he : e∈entries17)
    (h : Normalized54 s.B s.D s.u e.label) : EntryCompatible e := by
  rw [←rows17Exact56] at he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact rowCompatible56 s r.1 r.2.1 r.2.2 (List.all_eq_true.mp rows17Audit56 r hr) h
end Stage56
#print axioms Stage56.rows17Exact56
#print axioms Stage56.rows17Audit56
#print axioms Stage56.local17Arithmetic56
