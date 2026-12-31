import Round070
import Round071
import Round072
import Round073
import Round074
import Round075
import Round076
import Round077
import Round078
import Round079
namespace Stage54
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11DirectPart07 : List Case := casesRound070 ++ casesRound071 ++ casesRound072 ++ casesRound073 ++ casesRound074 ++ casesRound075 ++ casesRound076 ++ casesRound077 ++ casesRound078 ++ casesRound079
theorem alt11DirectPartOK07 : alt11DirectPart07.all (excluded (makeFields roundPlan) 8)=true := by
  simp only [alt11DirectPart07,List.all_append,checkRound070,checkRound071,checkRound072,checkRound073,checkRound074,checkRound075,checkRound076,checkRound077,checkRound078,checkRound079,Bool.and_self]
end Stage54
#print axioms Stage54.alt11DirectPartOK07
