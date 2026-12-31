import Round040
import Round041
import Round042
import Round043
import Round044
import Round045
import Round046
import Round047
import Round048
import Round049
namespace Stage54
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11DirectPart04 : List Case := casesRound040 ++ casesRound041 ++ casesRound042 ++ casesRound043 ++ casesRound044 ++ casesRound045 ++ casesRound046 ++ casesRound047 ++ casesRound048 ++ casesRound049
theorem alt11DirectPartOK04 : alt11DirectPart04.all (excluded (makeFields roundPlan) 8)=true := by
  simp only [alt11DirectPart04,List.all_append,checkRound040,checkRound041,checkRound042,checkRound043,checkRound044,checkRound045,checkRound046,checkRound047,checkRound048,checkRound049,Bool.and_self]
end Stage54
#print axioms Stage54.alt11DirectPartOK04
