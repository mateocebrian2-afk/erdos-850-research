import ScopeRowData56
namespace Stage56
open Stage51 Stage52 Stage53 Stage54 Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def scopeEntry56 (r : Nat × Stage50.Chart × Nat × Case) : Option SpecScopeEntry :=
  match scopeSpecs55[r.2.2.1]? with
  | none => none
  | some (_,rs) => some ⟨r.2.1,rs,r.2.2.2⟩

def scopeEntries56 (k : Nat) : List SpecScopeEntry :=
  (scopeRowData56.filter (fun r => r.1==k)).filterMap scopeEntry56

theorem scopeEntryLocal56 (s : Input55) (k : Nat) (e : SpecScopeEntry)
    (he : e∈scopeEntries56 k) (h : Normalized54 s.B s.D s.u e.label) :
    localCompatibleSpec e := by
  obtain ⟨r,hr,hre⟩ := List.mem_filterMap.mp he
  have hr' := (List.mem_filter.mp hr).1
  have hlabel : e.label=r.2.1 := by
    unfold scopeEntry56 at hre
    split at hre
    · contradiction
    · cases hre
      rfl
  obtain ⟨rs,hs,hJ⟩ := scopeRowDataCompatible56 s r hr' (hlabel ▸ h)
  simp only [scopeEntry56,hs,Option.some.injEq] at hre
  subst e
  exact hJ

theorem scopedCounts56 :
    (scopeEntries56 17).length=38 ∧ (scopeEntries56 19).length=80 ∧
    (scopeEntries56 23).length=71 ∧ (scopeEntries56 29).length=126 := by native_decide

theorem scopeCover19_56 :
    (rejected (Stage50.projRows Stage50.roots12 19 Stage50.f19)).all
      (fun q => (scopedOriginalsSpec (scopeEntries56 19)).contains q)=true := by native_decide
theorem scopeCover23_56 :
    (rejected (Stage50.projRows Stage50.roots12 23 Stage50.f23)).all
      (fun q => (scopedOriginalsSpec (scopeEntries56 23)).contains q)=true := by native_decide
theorem scopeCover29_56 :
    (rejected (Stage50.projRows Stage50.roots12 29 Stage50.f29)).all
      (fun q => (scopedOriginalsSpec (scopeEntries56 29)).contains q)=true := by native_decide

def ScopeChecks56 (k : Nat) : Prop :=
  (scopeEntries56 k).all (fun e => excludedFast (buildRaw e.spec) 128 e.c)=true

theorem scope19Rejects56 (s : Input55) (hc : ScopeChecks56 19) :
    Stage50.ProjRejects (Normalized54 s.B s.D s.u) Stage50.roots12 19 Stage50.f19 :=
  scopedProjectionSpec _ _ _ _ hc scopeCover19_56 _ (normalizedProjection54 s.B s.D s.u) (scopeEntryLocal56 s 19)
theorem scope23Rejects56 (s : Input55) (hc : ScopeChecks56 23) :
    Stage50.ProjRejects (Normalized54 s.B s.D s.u) Stage50.roots12 23 Stage50.f23 :=
  scopedProjectionSpec _ _ _ _ hc scopeCover23_56 _ (normalizedProjection54 s.B s.D s.u) (scopeEntryLocal56 s 23)
theorem scope29Rejects56 (s : Input55) (hc : ScopeChecks56 29) :
    Stage50.ProjRejects (Normalized54 s.B s.D s.u) Stage50.roots12 29 Stage50.f29 :=
  scopedProjectionSpec _ _ _ _ hc scopeCover29_56 _ (normalizedProjection54 s.B s.D s.u) (scopeEntryLocal56 s 29)
end Stage56
#print axioms Stage56.scopeEntryLocal56
#print axioms Stage56.scopeCover19_56
#print axioms Stage56.scopeCover23_56
#print axioms Stage56.scopeCover29_56
#print axioms Stage56.scope19Rejects56
#print axioms Stage56.scope23Rejects56
#print axioms Stage56.scope29Rejects56
