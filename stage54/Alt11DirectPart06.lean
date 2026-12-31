import Round060
import Round061
import Round062
import Round063
import Round064
import Round065
import Round066
import Round067
import Round068
import Round069
namespace Stage54
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11DirectPart06 : List Case := casesRound060 ++ casesRound061 ++ casesRound062 ++ casesRound063 ++ casesRound064 ++ casesRound065 ++ casesRound066 ++ casesRound067 ++ casesRound068 ++ casesRound069
theorem alt11DirectPartOK06 : alt11DirectPart06.all (excluded (makeFields roundPlan) 8)=true := by
  simp only [alt11DirectPart06,List.all_append,checkRound060,checkRound061,checkRound062,checkRound063,checkRound064,checkRound065,checkRound066,checkRound067,checkRound068,checkRound069,Bool.and_self]
end Stage54
#print axioms Stage54.alt11DirectPartOK06
