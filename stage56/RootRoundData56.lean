import RootCaseData56_00
import RootCaseData56_01
import RootCaseData56_02
import RootCaseData56_03
import RootCaseData56_04
import RootCaseData56_05
import RootCaseData56_06
import RoundCaseData56_00
import RoundCaseData56_01
import RoundCaseData56_02
import RoundCaseData56_03
import RoundCaseData56_04
import RoundCaseData56_05
import RoundCaseData56_06
import RoundCaseData56_07
import RoundCaseData56_08
import RoundCaseData56_09
import RoundCaseData56_10
import RoundBridge56
import RootCoverage51
namespace Stage56
open Stage51 Stage52 Stage54 Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def RootCases56 : List Case := RootCaseData56_00++RootCaseData56_01++RootCaseData56_02++RootCaseData56_03++RootCaseData56_04++RootCaseData56_05++RootCaseData56_06
theorem RootDataCount56 : RootCases56.length=24112 := by native_decide
def RoundCases56 : List Case := RoundCaseData56_00++RoundCaseData56_01++RoundCaseData56_02++RoundCaseData56_03++RoundCaseData56_04++RoundCaseData56_05++RoundCaseData56_06++RoundCaseData56_07++RoundCaseData56_08++RoundCaseData56_09++RoundCaseData56_10
theorem RoundDataCount56 : RoundCases56.length=40437 := by native_decide
end Stage56
#print axioms Stage56.RootDataCount56
#print axioms Stage56.RoundDataCount56
