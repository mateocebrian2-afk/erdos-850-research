import Round030
import Round031
import Round032
import Round033
import Round034
import Round035
import Round036
import Round037
import Round038
import Round039
namespace Stage54
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11DirectPart03 : List Case := casesRound030 ++ casesRound031 ++ casesRound032 ++ casesRound033 ++ casesRound034 ++ casesRound035 ++ casesRound036 ++ casesRound037 ++ casesRound038 ++ casesRound039
theorem alt11DirectPartOK03 : alt11DirectPart03.all (excluded (makeFields roundPlan) 8)=true := by
  simp only [alt11DirectPart03,List.all_append,checkRound030,checkRound031,checkRound032,checkRound033,checkRound034,checkRound035,checkRound036,checkRound037,checkRound038,checkRound039,Bool.and_self]
end Stage54
#print axioms Stage54.alt11DirectPartOK03
