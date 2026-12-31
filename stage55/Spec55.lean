import Prepare55
namespace Stage55
open Stage51 Stage52 Stage54
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem makeFieldHeader55 (l g : Nat) :
    (makeField l g).l=l ∧ (makeField l g).root=g := by
  constructor <;> rfl

theorem rawAux55 (l g n : Nat) (hm : (l,g)∈auxPairs54) (hL : l-1∣n) :
    rawOK55 (makeRaw (l,g)) n := by
  unfold makeRaw
  split
  · rename_i hsmall
    have H := makeFieldHeader55 l g
    change FieldOK55 (makeField l g) n
    refine ⟨?_,?_⟩
    · simpa only [H.1,H.2] using auxRoot55 l g n hm hL
    · exact List.all_eq_true.mp auxFields54 (l,g) (List.mem_filter.mpr ⟨hm,by simpa using hsmall⟩)
  · exact auxRoot55 l g n hm hL

def specAudit55 (rs : Specs) (m M : Nat) : Bool :=
  match rs with
  | [] => true
  | (k,ls)::rest => (k>0) && M%(m*k)==0 &&
    ls.all (fun p => auxPairs54.contains p && (m*k)%(p.1-1)==0) &&
    specAudit55 rest (m*k) M

theorem specAuditSound55 (rs : Specs) (m M : Nat) (h : specAudit55 rs m M=true) :
    rawPlanOK55 (buildRaw rs) m M := by
  induction rs generalizing m with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨k,ls⟩
    simp only [specAudit55,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hk,hn⟩,hl⟩,hr⟩ := h
    refine ⟨hk,Nat.dvd_of_mod_eq_zero hn,?_,ih (m*k) hr⟩
    intro raw hm
    obtain ⟨⟨l,g⟩,hmem,rfl⟩ := List.mem_map.mp hm
    have H := List.all_eq_true.mp hl (l,g) hmem
    simp only [Bool.and_eq_true,beq_iff_eq] at H
    exact rawAux55 l g (m*k) (List.contains_iff_mem.mp H.1) (Nat.dvd_of_mod_eq_zero H.2)

theorem compatibleSpec55 (s : Input55) (c : Case) (M req : Nat) (rs : Specs)
    (h : CaseAligned55 s c M) (hpart : M.gcd 4096∣64) (hreq : req∣E55 s)
    (haudit : specAudit55 rs 1 M=true) :
    Stage52.Compatible c req (evaluate c (prepareHybrid c (buildRaw rs)).1)
      (prepareHybrid c (buildRaw rs)).2 1 (J55 s c M) (E55 s) :=
  compatibleHybrid55 s c M 1 req _ _ h hpart hreq
    (preparedValid55 c (buildRaw rs) 1 M (specAuditSound55 rs 1 M haudit))

theorem specHybridRoot55 : specAudit55 rootPlan 1 60480=true := by native_decide
theorem specHybridRound55 : specAudit55 roundPlan 1 665280=true := by native_decide

theorem specCompatible8AndReq55 (s : Input55) (c : Case) (M : Nat) (rs : Specs)
    (h : CaseAligned55 s c M) (hpart : M.gcd 4096∣64) (haudit : specAudit55 rs 1 M=true) :
    ∃ J E, let prep := prepareHybrid c (buildRaw rs)
      Stage52.Compatible c 8 (evaluate c prep.1) prep.2 1 J E ∧
      Stage52.Compatible c (req54 c.A) (evaluate c prep.1) prep.2 1 J E :=
  ⟨J55 s c M,E55 s,compatibleSpec55 s c M 8 rs h hpart (inputReq8_55 s) haudit,
    compatibleSpec55 s c M (req54 c.A) rs h hpart (inputReqDiv55 s c M h) haudit⟩

end Stage55
#print axioms Stage55.rawAux55
#print axioms Stage55.specAuditSound55
#print axioms Stage55.compatibleSpec55
#print axioms Stage55.specCompatible8AndReq55
