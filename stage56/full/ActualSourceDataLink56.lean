import Structural56
import NormalizedClosure54
namespace Stage56
open Stage51 Stage52 Stage53 Stage54 Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Verify identity of copied lists against the original data declarations,
    re-elaborated verbatim in an isolated data-only snapshot. No numerical
    rejection theorem is replaced or assumed in that snapshot. -/
theorem rootSource56 : RootCases56=initialCases53 := by rfl
theorem roundSource56 : RoundCases56=direct11Cases := by rfl
theorem alt11Source56 : Alt11Bundles56=reducedBundles11 := by rfl
theorem reduced13Source56 : Reduced13Bundles56=reducedBundles13 := by rfl
theorem direct13Source56 : Direct13Bundles56=direct13Bundles := by rfl

def toScopeEntry56 (e : SpecScopeEntry) : ScopeEntry :=
  ⟨e.label,buildRaw e.spec,e.c⟩
theorem scope19Source56 : (scopeEntries56 19).map toScopeEntry56=entries19 := by rfl
theorem scope23Source56 : (scopeEntries56 23).map toScopeEntry56=entries23 := by rfl
theorem scope29Source56 : scopeEntries56 29=entries29 := by rfl

/-- Exact source-data bridge to the previous eight checked Boolean
    propositions. This version was checked against data-only original
    declarations; the actual certificate proofs are separate. -/
theorem sourceChecks56
    (h0 : initialCases53.all (excluded (makeFields rootPlan) 8)=true)
    (h11d : direct11Cases.all (excluded (makeFields roundPlan) 8)=true)
    (h11r : reducedBundles11.all reducedChecked54=true)
    (h13d : direct13Bundles.all r13Checked=true)
    (h13r : reducedBundles13.all reducedChecked54=true)
    (h19 : entries19.all (fun e => excludedFast e.plan 128 e.c)=true)
    (h23 : entries23.all (fun e => excludedFast e.plan 128 e.c)=true)
    (h29 : entries29.all (fun e => excludedFast (buildRaw e.spec) 128 e.c)=true) :
    FiniteChecks56 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [RootChecks56,rootSource56] using h0
  · simpa only [RoundChecks56,roundSource56] using h11d
  · simpa only [ReducedChecks56,alt11Source56] using h11r
  · simpa only [Direct13Checks56,direct13Source56] using h13d
  · simpa only [ReducedChecks56,reduced13Source56] using h13r
  · rw [←scope19Source56,List.all_map] at h19
    exact h19
  · rw [←scope23Source56,List.all_map] at h23
    exact h23
  · simpa only [ScopeChecks56,scope29Source56] using h29
end Stage56
#print axioms Stage56.rootSource56
#print axioms Stage56.roundSource56
#print axioms Stage56.alt11Source56
#print axioms Stage56.reduced13Source56
#print axioms Stage56.direct13Source56
#print axioms Stage56.scope19Source56
#print axioms Stage56.scope23Source56
#print axioms Stage56.scope29Source56
#print axioms Stage56.sourceChecks56
