import Round090
import Round091
import Round092
import Round093
import Round094
import Round095
import Round096
import Round097
import Round098
import Round099
namespace Stage54
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11DirectPart09 : List Case := casesRound090 ++ casesRound091 ++ casesRound092 ++ casesRound093 ++ casesRound094 ++ casesRound095 ++ casesRound096 ++ casesRound097 ++ casesRound098 ++ casesRound099
theorem alt11DirectPartOK09 : alt11DirectPart09.all (excluded (makeFields roundPlan) 8)=true := by
  simp only [alt11DirectPart09,List.all_append,checkRound090,checkRound091,checkRound092,checkRound093,checkRound094,checkRound095,checkRound096,checkRound097,checkRound098,checkRound099,Bool.and_self]
end Stage54
#print axioms Stage54.alt11DirectPartOK09
