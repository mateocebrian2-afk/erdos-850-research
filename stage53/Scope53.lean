import Fast53
import Grouped52
namespace Stage53
open Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

structure ScopeEntry where
  label : Stage50.Chart
  plan : RawPlan
  c : Stage51.Case

def localCompatible (e : ScopeEntry) : Prop :=
  ∃ J E, let prep := prepareHybrid e.c e.plan
    Compatible e.c 64 (evaluate e.c prep.1) prep.2 1 J E

def scopedLinks (es : List ScopeEntry) : List (Chart × Chart) :=
  links.filter (fun r => (es.map ScopeEntry.label).contains (tup r.2))

def scopedOriginals (es : List ScopeEntry) : List Stage50.Chart :=
  (scopedLinks es).map (fun r => tup r.1)

theorem scopedRejects (es : List ScopeEntry) (scope : List Stage50.Chart)
    (checks : es.all (fun e => excludedFast e.plan 128 e.c)=true)
    (coverage : scope.all (fun q => (scopedOriginals es).contains q)=true)
    (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocal : ∀ e∈es, good e.label → localCompatible e) :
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
  exact excludedFastSound e.plan 128 e.c (List.all_eq_true.mp checks e he') J E hC

theorem scopedProjection (es : List ScopeEntry) (ps : List Stage50.Chart) (k : Nat) (s : String)
    (checks : es.all (fun e => excludedFast e.plan 128 e.c)=true)
    (coverage : (rejected (Stage50.projRows ps k s)).all (fun q => (scopedOriginals es).contains q)=true)
    (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocal : ∀ e∈es, good e.label → localCompatible e) :
    Stage50.ProjRejects good ps k s :=
  fromRejected good ps k s (scopedRejects es _ checks coverage good hproj hlocal)

end Stage53
#print axioms Stage53.scopedRejects
#print axioms Stage53.scopedProjection
