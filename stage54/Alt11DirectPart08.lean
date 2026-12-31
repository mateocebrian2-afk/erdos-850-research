import Round080
import Round081
import Round082
import Round083
import Round084
import Round085
import Round086
import Round087
import Round088
import Round089
namespace Stage54
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11DirectPart08 : List Case := casesRound080 ++ casesRound081 ++ casesRound082 ++ casesRound083 ++ casesRound084 ++ casesRound085 ++ casesRound086 ++ casesRound087 ++ casesRound088 ++ casesRound089
theorem alt11DirectPartOK08 : alt11DirectPart08.all (excluded (makeFields roundPlan) 8)=true := by
  simp only [alt11DirectPart08,List.all_append,checkRound080,checkRound081,checkRound082,checkRound083,checkRound084,checkRound085,checkRound086,checkRound087,checkRound088,checkRound089,Bool.and_self]
end Stage54
#print axioms Stage54.alt11DirectPartOK08
