import Round050
import Round051
import Round052
import Round053
import Round054
import Round055
import Round056
import Round057
import Round058
import Round059
namespace Stage54
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11DirectPart05 : List Case := casesRound050 ++ casesRound051 ++ casesRound052 ++ casesRound053 ++ casesRound054 ++ casesRound055 ++ casesRound056 ++ casesRound057 ++ casesRound058 ++ casesRound059
theorem alt11DirectPartOK05 : alt11DirectPart05.all (excluded (makeFields roundPlan) 8)=true := by
  simp only [alt11DirectPart05,List.all_append,checkRound050,checkRound051,checkRound052,checkRound053,checkRound054,checkRound055,checkRound056,checkRound057,checkRound058,checkRound059,Bool.and_self]
end Stage54
#print axioms Stage54.alt11DirectPartOK05
