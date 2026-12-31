import ActualSourceDataLink56
import ActualOriginalStructureLink56
import MatveevExternal56
namespace Stage56
open Stage51 Stage52 Stage53 Stage54 Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem finiteChecksFromOriginal56 : FiniteChecks56 :=
  sourceChecks56 initialChecks53 direct11Checked allReducedChecks11
    direct13Checked allReducedChecks13 allChecks19 allChecks23 allChecks29

theorem noBajaUsingMatveev56 {p q a b c d t u : Nat}
    (s : Cubic850.Baja23 p q a b c d t u)
    (hu : u=5 ∨ u=7) (hMatveev : MatveevQThree56) : False :=
  noBajaFromArchived56 s s.basic (Cubic850.descenso850 s) hu
    finiteChecksFromOriginal56 (specializeMatveev56 hMatveev)
end Stage56
#print axioms Stage56.finiteChecksFromOriginal56
#print axioms Stage56.noBajaUsingMatveev56
