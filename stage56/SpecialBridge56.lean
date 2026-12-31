import LiftBridge56
import Bridge51
import Special52
import BundleCoverage51
import Verified52
namespace Stage56
open Stage51 Stage52 Stage54 Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def specialAudit56 : Bool :=
  fieldsAudit55 (makeFields Stage52.ps) 1 8648640 &&
  directAudit56 Stage52.large 8648640 && Stage52.parent.A%35==0 &&
  Stage52.lifts.all (fun (ls,t) =>
    t.m==8648640 && t.k==17 &&
    liftAudit56 Stage52.parent t && t.child.A%35==0 &&
    directAudit56 ls (t.m*t.k))

theorem allSpecialAudit56 : specialAudit56=true := by native_decide

theorem specialCompatibleData56 (s : Input55) (item : List (Nat×Nat) × Lift)
    (hi : item∈Stage52.lifts)
    (h : Normalized54 s.B s.D s.u (chartOfLift item.2)) :
    liftArithmetic56 (makeFields Stage52.ps) Stage52.large item.1 Stage52.parent item.2 := by
  rcases item with ⟨ls,t⟩
  have H := allSpecialAudit56
  simp only [specialAudit56,Bool.and_eq_true,beq_iff_eq] at H
  have ht := List.all_eq_true.mp H.2 (ls,t) hi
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
  have hpart : (t.m*t.k).gcd 4096∣64 := by rw [hm,hk]; decide
  have hfs : fieldsAudit55 (makeFields Stage52.ps) 1 t.m=true := by rw [hm];exact H.1.1.1
  have hlarge : directAudit56 Stage52.large t.m=true := by rw [hm];exact H.1.1.2
  exact liftCompatible56 s (makeFields Stage52.ps) Stage52.large ls Stage52.parent t hc ht.1.1.2 hpart
    (Nat.dvd_of_mod_eq_zero H.1.2) (Nat.dvd_of_mod_eq_zero ht.1.2) hfs hlarge ht.2

theorem specialLabelsExact56 :
    (Stage52.specials.zip Stage52.lifts).all (fun (q,x) => q==chartOfLift x.2)=true := by native_decide

theorem specialReject56 (s : Input55) (item : (List (Nat×Nat) × Lift) × String)
    (hi : item∈Stage52.lifts.zip Stage52.certs)
    (h : Normalized54 s.B s.D s.u (chartOfLift item.1.2)) : False := by
  rcases item with ⟨⟨ls,t⟩,cert⟩
  have hmem := (List.of_mem_zip hi).1
  obtain ⟨Jp,Ep,J,E,hp,hbig,hJ,hE,hg,hq,hl⟩ := specialCompatibleData56 s (ls,t) hmem h
  have H := allSpecialAudit56
  simp only [specialAudit56,Bool.and_eq_true,beq_iff_eq] at H
  have ht := List.all_eq_true.mp H.2 (ls,t) hmem
  simp only [Bool.and_eq_true,beq_iff_eq] at ht
  have hm := ht.1.1.1.1
  have hk := ht.1.1.1.2
  have hpair : Stage52.lifts.all (fun (_,t) => t.pairs==Stage52.pairs)=true := by native_decide
  have heq := beq_iff_eq.mp (List.all_eq_true.mp hpair (ls,t) hmem)
  have hc : samePairs (parentPairs (makeFields Stage52.ps) Stage52.large Stage52.parent) t.pairs=true := by rw [heq];exact Stage52.parentOK
  have hpM : (prepare Stage52.parent (makeFields Stage52.ps)).foldl (fun n (k,_) => n*k) 1=t.m := by rw [hm];native_decide
  exact certifiedNoLift (makeFields Stage52.ps) Stage52.large ls Stage52.parent t cert Jp Ep J E
    hc hpM hp hbig (List.all_eq_true.mp Stage52.allLifts _ hi)
    (by rw [hm];decide) (by rw [hk];decide) hJ hE hg hq hl

end Stage56
#print axioms Stage56.allSpecialAudit56
#print axioms Stage56.specialCompatibleData56
#print axioms Stage56.specialReject56
