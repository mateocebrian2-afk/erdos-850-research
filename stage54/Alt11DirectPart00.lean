import Round000
import Round001
import Round002
import Round003
import Round004
import Round005
import Round006
import Round007
import Round008
import Round009
namespace Stage54
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11DirectPart00 : List Case := casesRound000 ++ casesRound001 ++ casesRound002 ++ casesRound003 ++ casesRound004 ++ casesRound005 ++ casesRound006 ++ casesRound007 ++ casesRound008 ++ casesRound009
theorem alt11DirectPartOK00 : alt11DirectPart00.all (excluded (makeFields roundPlan) 8)=true := by
  simp only [alt11DirectPart00,List.all_append,checkRound000,checkRound001,checkRound002,checkRound003,checkRound004,checkRound005,checkRound006,checkRound007,checkRound008,checkRound009,Bool.and_self]
end Stage54
#print axioms Stage54.alt11DirectPartOK00
