import Round010
import Round011
import Round012
import Round013
import Round014
import Round015
import Round016
import Round017
import Round018
import Round019
namespace Stage54
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11DirectPart01 : List Case := casesRound010 ++ casesRound011 ++ casesRound012 ++ casesRound013 ++ casesRound014 ++ casesRound015 ++ casesRound016 ++ casesRound017 ++ casesRound018 ++ casesRound019
theorem alt11DirectPartOK01 : alt11DirectPart01.all (excluded (makeFields roundPlan) 8)=true := by
  simp only [alt11DirectPart01,List.all_append,checkRound010,checkRound011,checkRound012,checkRound013,checkRound014,checkRound015,checkRound016,checkRound017,checkRound018,checkRound019,Bool.and_self]
end Stage54
#print axioms Stage54.alt11DirectPartOK01
