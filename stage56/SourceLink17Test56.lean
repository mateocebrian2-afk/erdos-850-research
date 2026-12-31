import ScopeDataProof56
import Certified17_53
namespace Stage56
open Stage51 Stage52 Stage53 Stage54 Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem scopeCopy17Exact56 :
    (scopeEntries56 17).map (fun e => (⟨e.label,buildRaw e.spec,e.c⟩ : Stage53.Entry))=entries17 := by rfl
end Stage56
#print axioms Stage56.scopeCopy17Exact56
