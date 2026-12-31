import Round020
import Round021
import Round022
import Round023
import Round024
import Round025
import Round026
import Round027
import Round028
import Round029
namespace Stage54
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11DirectPart02 : List Case := casesRound020 ++ casesRound021 ++ casesRound022 ++ casesRound023 ++ casesRound024 ++ casesRound025 ++ casesRound026 ++ casesRound027 ++ casesRound028 ++ casesRound029
theorem alt11DirectPartOK02 : alt11DirectPart02.all (excluded (makeFields roundPlan) 8)=true := by
  simp only [alt11DirectPart02,List.all_append,checkRound020,checkRound021,checkRound022,checkRound023,checkRound024,checkRound025,checkRound026,checkRound027,checkRound028,checkRound029,Bool.and_self]
end Stage54
#print axioms Stage54.alt11DirectPartOK02
