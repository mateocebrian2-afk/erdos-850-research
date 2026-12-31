import Certified29Part0
import Certified29Part1
import Certified29Part2
import Certified29Part3
import Certified29Part4
namespace Stage53
open Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def entries29 : List SpecScopeEntry := entries29Part0 ++ entries29Part1 ++ entries29Part2 ++ entries29Part3 ++ entries29Part4
theorem allChecks29 : entries29.all (fun e => excludedFast (buildRaw e.spec) 128 e.c)=true := by
  simp only [entries29,List.all_append,checks29Part0,checks29Part1,checks29Part2,checks29Part3,checks29Part4,Bool.and_self]
theorem coverage29 : (rejected (Stage50.projRows Stage50.roots12 29 Stage50.f29)).all (fun q => (scopedOriginalsSpec entries29).contains q)=true := by native_decide
theorem period29FromCertificates (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocal : ∀ e∈entries29, good e.label → localCompatibleSpec e) :
    Stage50.ProjRejects good Stage50.roots12 29 Stage50.f29 :=
  scopedProjectionSpec entries29 Stage50.roots12 29 Stage50.f29 allChecks29 coverage29 good hproj hlocal
end Stage53
#print axioms Stage53.allChecks29
#print axioms Stage53.coverage29
#print axioms Stage53.period29FromCertificates
