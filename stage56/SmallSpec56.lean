import Spec55
namespace Stage56
open Stage51 Stage52 Stage54 Stage55
set_option maxHeartbeats 0

def smallSpec56 (rs : Specs) : Bool :=
  rs.all (fun (_,ls) => ls.all (fun p => p.1≤100000))

/-- The registry already checked every small field table, so a pure
    small-field plan needs no repeated numerical table regeneration. -/
theorem smallFieldsAudit56 (rs : Specs) (m M : Nat)
    (ha : specAudit55 rs m M=true) (hs : smallSpec56 rs=true) :
    fieldsAudit55 (makeFields rs) m M=true := by
  induction rs generalizing m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k,ls⟩
    simp only [specAudit55,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha
    simp only [smallSpec56,List.all_cons,Bool.and_eq_true] at hs
    obtain ⟨⟨⟨hk,hn⟩,hl⟩,hr⟩ := ha
    change fieldsAudit55 ((k,ls.map (fun (l,g) => makeField l g))::makeFields rest) m M=true
    simp only [fieldsAudit55,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    refine ⟨⟨⟨hk,hn⟩,?_⟩,ih (m*k) hr hs.2⟩
    apply List.all_eq_true.mpr
    intro F hF
    obtain ⟨⟨l,g⟩,hmem,rfl⟩ := List.mem_map.mp hF
    have H := List.all_eq_true.mp hl (l,g) hmem
    simp only [Bool.and_eq_true,beq_iff_eq] at H
    have hsmall := List.all_eq_true.mp hs.1 (l,g) hmem
    have hfield := List.all_eq_true.mp auxFields54 (l,g) (List.mem_filter.mpr ⟨List.contains_iff_mem.mp H.1,hsmall⟩)
    have hhead := makeFieldHeader55 l g
    simp only [Bool.and_eq_true,beq_iff_eq,hhead.1,hhead.2]
    exact ⟨⟨H.1,H.2⟩,hfield⟩
end Stage56
#print axioms Stage56.smallFieldsAudit56
