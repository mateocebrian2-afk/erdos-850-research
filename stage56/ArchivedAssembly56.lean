import SourceDataLink56
import OriginalStructureLink56
import MatveevExternal56
namespace Stage56
open Stage51 Stage52 Stage53 Stage54 Stage55
set_option maxHeartbeats 0

/-- All arithmetic and all coverage implications are combined into a
    single theorem. The displayed hypotheses are exactly the earlier
    structural conclusions and the earlier Boolean computation results,
    together with the external Matveev theorem over Q. -/
theorem descendingFromArchived56 {p q a b c d t u : Nat}
    (s : Cubic850.Baja23 p q a b c d t u)
    (hb : ArchivedBasic56 p q a b c d t u)
    (hd : Cubic850.Descenso23 p q a b c d t u)
    (hu : u=5 ∨ u=7)
    (h0 : initialCases53.all (excluded (makeFields rootPlan) 8)=true)
    (h11d : direct11Cases.all (excluded (makeFields roundPlan) 8)=true)
    (h11r : reducedBundles11.all reducedChecked54=true)
    (h13d : direct13Bundles.all r13Checked=true)
    (h13r : reducedBundles13.all reducedChecked54=true)
    (h19 : entries19.all (fun e => excludedFast e.plan 128 e.c)=true)
    (h23 : entries23.all (fun e => excludedFast e.plan 128 e.c)=true)
    (h29 : entries29.all (fun e => excludedFast (buildRaw e.spec) 128 e.c)=true)
    (hMatveev : MatveevQThree56) : False :=
  noBajaFromArchived56 s hb hd hu
    (sourceChecks56 h0 h11d h11r h13d h13r h19 h23 h29) (specializeMatveev56 hMatveev)

end Stage56
#print axioms Stage56.descendingFromArchived56
