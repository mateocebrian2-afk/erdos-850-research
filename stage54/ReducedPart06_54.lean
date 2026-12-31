import ReducedCore54
import Reduced0_090
import Reduced1_000
import Reduced1_001
import Reduced1_002
import Reduced1_003
import Reduced1_004
import Reduced1_005
import Reduced1_006
import Reduced1_007
import Reduced1_008
import Reduced1_009
import Reduced1_010
import Reduced1_011
import Reduced1_012
import Reduced1_013
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def reducedPart06 : List ReducedBundle54 := [Reduced0_090.bundle,Reduced1_000.bundle,Reduced1_001.bundle,Reduced1_002.bundle,Reduced1_003.bundle,Reduced1_004.bundle,Reduced1_005.bundle,Reduced1_006.bundle,Reduced1_007.bundle,Reduced1_008.bundle,Reduced1_009.bundle,Reduced1_010.bundle,Reduced1_011.bundle,Reduced1_012.bundle,Reduced1_013.bundle]
theorem reducedPartOK06 : reducedPart06.all reducedChecked54=true := by
  simp only [reducedPart06,List.all_cons,List.all_nil,Reduced0_090.checkedBundle,Reduced1_000.checkedBundle,Reduced1_001.checkedBundle,Reduced1_002.checkedBundle,Reduced1_003.checkedBundle,Reduced1_004.checkedBundle,Reduced1_005.checkedBundle,Reduced1_006.checkedBundle,Reduced1_007.checkedBundle,Reduced1_008.checkedBundle,Reduced1_009.checkedBundle,Reduced1_010.checkedBundle,Reduced1_011.checkedBundle,Reduced1_012.checkedBundle,Reduced1_013.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.reducedPartOK06
