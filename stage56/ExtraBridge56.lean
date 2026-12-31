import LiftBridge56
import Extra54
namespace Stage56
open Stage51 Stage52 Stage54 Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def extraAudit56 (b : ExtraBundle) : Bool :=
  fieldsAudit55 (makeFields b.spec) 1 8648640 &&
  directAudit56 bigParent 8648640 && b.parent.A%35==0 &&
  b.lifts.all (fun (ls,t) =>
    t.m==8648640 && t.k==17 &&
    liftAudit56 b.parent t && t.child.A%35==0 &&
    directAudit56 ls (t.m*t.k))

def extraPlans56 : List Specs := [plan720720,plan1081080]
def extraTests56 : List (List (Nat×Nat)) :=
  [newTests720720,newTests1081080,newTests12252240,newTests18378360]
def extraLite56 (b : ExtraBundle) : Bool :=
  extraPlans56.contains b.spec && b.parent.A%35==0 &&
  b.lifts.all (fun (ls,t) => t.m==8648640 && t.k==17 &&
    liftAudit56 b.parent t && t.child.A%35==0 && extraTests56.contains ls)
theorem extraPlanFields56 : extraPlans56.all (fun p => fieldsAudit55 (makeFields p) 1 8648640)=true := by native_decide
theorem extraBig56 : directAudit56 bigParent 8648640=true := by native_decide
theorem extraTestsAudit56 : extraTests56.all (fun ls => directAudit56 ls 147026880)=true := by native_decide
theorem extraLiteAll56 : extraBundles.all extraLite56=true := by native_decide

theorem allExtraAudit56 : extraBundles.all extraAudit56=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have H := List.all_eq_true.mp extraLiteAll56 b hb
  simp only [extraLite56,Bool.and_eq_true,beq_iff_eq] at H
  simp only [extraAudit56,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨⟨List.all_eq_true.mp extraPlanFields56 b.spec (List.contains_iff_mem.mp H.1.1),
    extraBig56⟩,H.1.2⟩,?_⟩
  apply List.all_eq_true.mpr
  intro item hi
  rcases item with ⟨ls,t⟩
  have ht := List.all_eq_true.mp H.2 (ls,t) hi
  simp only [Bool.and_eq_true,beq_iff_eq] at ht
  simp only [Bool.and_eq_true,beq_iff_eq]
  refine ⟨ht.1,?_⟩
  rw [ht.1.1.1.1,ht.1.1.1.2]
  exact List.all_eq_true.mp extraTestsAudit56 ls (List.contains_iff_mem.mp ht.2)

theorem extraCompatible56 (s : Input55) (e : ExtraBundle × ((List (Nat × Nat) × Lift) × String))
    (he : e∈extraEntries54) (h : Normalized54 s.B s.D s.u (extraLabel54 e)) :
    ExtraCompatible54 e := by
  obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp he
  obtain ⟨item,hi,hie⟩ := List.mem_map.mp hb'
  subst e
  rcases item with ⟨⟨ls,t⟩,cert⟩
  have H := List.all_eq_true.mp allExtraAudit56 b hb
  simp only [extraAudit56,Bool.and_eq_true,beq_iff_eq] at H
  have ht := List.all_eq_true.mp H.2 (ls,t) (List.of_mem_zip hi).1
  simp only [Bool.and_eq_true,beq_iff_eq] at ht
  have hvalid : validCase t.child=true := by
    have H := ht.1.1.2
    simp only [liftAudit56,Bool.and_eq_true] at H
    have HL := H.1.1.1.2
    simp only [validLift,Bool.and_eq_true] at HL
    exact HL.2
  have hc : CaseAligned55 s t.child (t.m*t.k) := ⟨hvalid,h⟩
  have hm := ht.1.1.1.1
  have hk := ht.1.1.1.2
  -- Parent and child periods are the exact periods of the checked lift.
  have hpart : (t.m*t.k).gcd 4096∣64 := by rw [hm,hk]; decide
  have hfs : fieldsAudit55 (makeFields b.spec) 1 t.m=true := by rw [hm];exact H.1.1.1
  have hlarge : directAudit56 bigParent t.m=true := by rw [hm];exact H.1.1.2
  exact liftCompatible56 s (makeFields b.spec) bigParent ls b.parent t hc ht.1.1.2 hpart
    (Nat.dvd_of_mod_eq_zero H.1.2) (Nat.dvd_of_mod_eq_zero ht.1.2) hfs hlarge ht.2

theorem extraRejectsArithmetic56 (s : Input55) :
    Stage50.Rejects (Normalized54 s.B s.D s.u) Stage50.extras17 Stage50.fextra :=
  extraRejectsFromChecks54 _ (extraCompatible56 s)
end Stage56
#print axioms Stage56.allExtraAudit56
#print axioms Stage56.extraCompatible56
#print axioms Stage56.extraRejectsArithmetic56
