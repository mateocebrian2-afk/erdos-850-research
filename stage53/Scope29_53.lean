import Fast53
import Grouped52
namespace Stage53
open Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

structure SpecScopeEntry where
  label : Stage50.Chart
  spec : Stage51.Specs
  c : Stage51.Case

def localCompatibleSpec (e : SpecScopeEntry) : Prop :=
  ∃ J E, let prep := prepareHybrid e.c (buildRaw e.spec)
    Compatible e.c 64 (evaluate e.c prep.1) prep.2 1 J E

def scopedLinksSpec (es : List SpecScopeEntry) : List (Chart × Chart) :=
  links.filter (fun r => (es.map SpecScopeEntry.label).contains (tup r.2))

def scopedOriginalsSpec (es : List SpecScopeEntry) : List Stage50.Chart :=
  (scopedLinksSpec es).map (fun r => tup r.1)

theorem scopedRejectsSpec (es : List SpecScopeEntry) (scope : List Stage50.Chart)
    (checks : es.all (fun e => excludedFast (buildRaw e.spec) 128 e.c)=true)
    (coverage : scope.all (fun q => (scopedOriginalsSpec es).contains q)=true)
    (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocal : ∀ e∈es, good e.label → localCompatibleSpec e) :
    ∀ q∈scope, ¬good q := by
  intro q hq hg
  have hc := List.contains_iff_mem.mp (List.all_eq_true.mp coverage q hq)
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hc
  have hlink := List.mem_filter.mp hr
  have hv := List.all_eq_true.mp allProjectionsValid r hlink.1
  have ht := List.contains_iff_mem.mp hlink.2
  obtain ⟨e,he',hlabel⟩ := List.mem_map.mp ht
  have htop : good (tup r.1) := by rw [he]; exact hg
  have hgood : good e.label := by rw [hlabel]; exact hproj _ _ hv htop
  obtain ⟨J,E,hC⟩ := hlocal e he' hgood
  exact excludedFastSound (buildRaw e.spec) 128 e.c (List.all_eq_true.mp checks e he') J E hC

theorem scopedProjectionSpec (es : List SpecScopeEntry) (ps : List Stage50.Chart) (k : Nat) (s : String)
    (checks : es.all (fun e => excludedFast (buildRaw e.spec) 128 e.c)=true)
    (coverage : (rejected (Stage50.projRows ps k s)).all (fun q => (scopedOriginalsSpec es).contains q)=true)
    (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocal : ∀ e∈es, good e.label → localCompatibleSpec e) :
    Stage50.ProjRejects good ps k s :=
  fromRejected good ps k s (scopedRejectsSpec es _ checks coverage good hproj hlocal)

end Stage53
#print axioms Stage53.scopedRejectsSpec
#print axioms Stage53.scopedProjectionSpec
