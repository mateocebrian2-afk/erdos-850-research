import Plan55
import AuxPrime54
import Plans51
namespace Stage55
open Stage51 Stage52 Stage54
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem auxRoot55 (l g n : Nat) (hm : (l,g)∈auxPairs54) (hL : l-1∣n) : RootOK55 l g n := by
  have H := List.contains_iff_mem.mp (List.all_eq_true.mp auxRegistry54 (l,g) hm)
  obtain ⟨d,hd,he⟩ := List.mem_map.mp H
  have hl := congrArg Prod.fst he
  have hg := congrArg Prod.snd he
  have A := primeOrder55 d (List.all_eq_true.mp allRegistryChecked54 d hd)
  rcases A with ⟨hp,hg0,hgl,ho⟩
  have bounds : auxPairs54.all (fun p => p.1>3 && p.1<100000000)=true := by native_decide
  have hb := List.all_eq_true.mp bounds (l,g) hm
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
  change d.l=l at hl
  change d.g=g at hg
  subst l
  subst g
  letI : Fact d.l.Prime := ⟨hp⟩
  exact ⟨hp,hb.1,hb.2,hL,natUnit55 hg0 hgl,ho⟩

def fieldsAudit55 (fs : Fields) (m M : Nat) : Bool :=
  match fs with
  | [] => true
  | (k,ls)::rest => (k>0) && M%(m*k)==0 &&
    ls.all (fun F => auxPairs54.contains (F.l,F.root) && (m*k)%(F.l-1)==0 && fieldOK F) &&
    fieldsAudit55 rest (m*k) M

theorem fieldsAuditSound55 (fs : Fields) (m M : Nat)
    (h : fieldsAudit55 fs m M=true) : FieldPlanOK55 fs m M := by
  induction fs generalizing m with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨k,ls⟩
    simp only [fieldsAudit55,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hk,hn⟩,hF⟩,hr⟩ := h
    refine ⟨hk,Nat.dvd_of_mod_eq_zero hn,?_,ih (m*k) hr⟩
    intro F hmem
    have H := List.all_eq_true.mp hF F hmem
    simp only [Bool.and_eq_true,beq_iff_eq] at H
    exact ⟨auxRoot55 F.l F.root (m*k) (List.contains_iff_mem.mp H.1.1) (Nat.dvd_of_mod_eq_zero H.1.2),H.2⟩

theorem rootFieldsAudit55 : fieldsAudit55 (makeFields rootPlan) 1 60480=true := by native_decide
theorem roundFieldsAudit55 : fieldsAudit55 (makeFields roundPlan) 1 665280=true := by native_decide

theorem rootCompatible55 (s : Input55) (c : Case) (h : CaseAligned55 s c 60480) :
    Stage51.Compatible c 8 (prepare c (makeFields rootPlan)) 1 (J55 s c 60480) (E55 s) :=
  compatibleFields55 s c 60480 1 8 _ h (by decide) (inputReq8_55 s)
    (fieldsAuditSound55 _ _ _ rootFieldsAudit55)

theorem roundCompatible55 (s : Input55) (c : Case) (h : CaseAligned55 s c 665280) :
    Stage51.Compatible c 8 (prepare c (makeFields roundPlan)) 1 (J55 s c 665280) (E55 s) :=
  compatibleFields55 s c 665280 1 8 _ h (by decide) (inputReq8_55 s)
    (fieldsAuditSound55 _ _ _ roundFieldsAudit55)

end Stage55
#print axioms Stage55.auxRoot55
#print axioms Stage55.fieldsAuditSound55
#print axioms Stage55.rootCompatible55
#print axioms Stage55.roundCompatible55
