import Round101
import Round105
namespace Stage54
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11DirectPart10 : List Case := casesRound101 ++ casesRound105
theorem alt11DirectPartOK10 : alt11DirectPart10.all (excluded (makeFields roundPlan) 8)=true := by
  simp only [alt11DirectPart10,List.all_append,checkRound101,checkRound105,Bool.and_self]
end Stage54
#print axioms Stage54.alt11DirectPartOK10
