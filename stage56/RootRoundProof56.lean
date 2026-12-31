import RootRoundData56
namespace Stage56
open Stage51 Stage52 Stage54 Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def round11Chart56 (c : Case) : Stage50.Chart := (c.u,665280,c.A,c.S%(665280/c.A))
def rootLabels56 := Std.HashSet.ofList (RootCases56.map rootChart)
def roundLabels56 := Std.HashSet.ofList (RoundCases56.map round11Chart56)

theorem rootCoverage56 : (Stage50.init.zip (Stage50.bits Stage50.f0)).all (fun (q,b) =>
    b || rootLabels56.contains q)=true := by native_decide

def RootChecks56 : Prop := RootCases56.all (excluded (makeFields rootPlan) 8)=true
def RoundChecks56 : Prop := RoundCases56.all (excluded (makeFields roundPlan) 8)=true

theorem rootRejects56 (s : Input55) (hc : RootChecks56) :
    Stage50.Rejects (Normalized54 s.B s.D s.u) Stage50.init Stage50.f0 := by
  intro q hq hg
  have H := List.all_eq_true.mp rootCoverage56 (q,false) hq
  have hm : rootLabels56.contains q=true := by simpa using H
  have hm' : q∈(RootCases56.map rootChart) := List.contains_iff_mem.mp (by simpa only [rootLabels56,Std.HashSet.contains_ofList] using hm)
  obtain ⟨c,hm,he⟩ := List.mem_map.mp hm'
  have hex := List.all_eq_true.mp hc c hm
  have hh : Normalized54 s.B s.D s.u (rootChart c) := by rw [he];exact hg
  have ha : CaseAligned55 s c 60480 := ⟨validFromExcluded56 _ _ _ hex,hh⟩
  exact exclusionSound (makeFields rootPlan) 8 c hex _ _ (rootCompatible55 s c ha)

theorem roundDirectReject56 (s : Input55) (hc : RoundChecks56)
    (q : Stage50.Chart) (hm : roundLabels56.contains q=true) : ¬Normalized54 s.B s.D s.u q := by
  intro hg
  have hm' : q∈(RoundCases56.map round11Chart56) := List.contains_iff_mem.mp (by simpa only [roundLabels56,Std.HashSet.contains_ofList] using hm)
  obtain ⟨c,hm,he⟩ := List.mem_map.mp hm'
  have hex := List.all_eq_true.mp hc c hm
  have hh : Normalized54 s.B s.D s.u (round11Chart56 c) := by rw [he];exact hg
  have ha : CaseAligned55 s c 665280 := ⟨validFromExcluded56 _ _ _ hex,hh⟩
  exact exclusionSound (makeFields roundPlan) 8 c hex _ _ (roundCompatible55 s c ha)
end Stage56
#print axioms Stage56.rootCoverage56
#print axioms Stage56.rootRejects56
#print axioms Stage56.roundDirectReject56
