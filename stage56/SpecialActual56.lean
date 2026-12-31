import SpecialBridge56
import Certified17_53
namespace Stage56
open Stage51 Stage52 Stage53 Stage54 Stage55
set_option maxHeartbeats 0

theorem specialActualLabels56 :
    specialEntries.all (fun e => e.1==chartOfLift e.2.1.2)=true := by native_decide

theorem specialActualCompatible56 (s : Input55) (e : Stage50.Chart × ((List (Nat×Nat) × Lift) × String))
    (he : e∈specialEntries) (h : Normalized54 s.B s.D s.u e.1) :
    SpecialCompat e.2 := by
  have H := beq_iff_eq.mp (List.all_eq_true.mp specialActualLabels56 e he)
  have he' : e.2∈Stage52.lifts.zip Stage52.certs := (List.of_mem_zip he).2
  have hi := (List.of_mem_zip he').1
  exact specialCompatibleData56 s e.2.1 hi (H ▸ h)
end Stage56
#print axioms Stage56.specialActualLabels56
#print axioms Stage56.specialActualCompatible56
