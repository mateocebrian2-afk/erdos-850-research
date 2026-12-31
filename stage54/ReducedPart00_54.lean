import ReducedCore54
import Reduced0_000
import Reduced0_001
import Reduced0_002
import Reduced0_003
import Reduced0_004
import Reduced0_005
import Reduced0_006
import Reduced0_007
import Reduced0_008
import Reduced0_009
import Reduced0_010
import Reduced0_011
import Reduced0_012
import Reduced0_013
import Reduced0_014
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def reducedPart00 : List ReducedBundle54 := [Reduced0_000.bundle,Reduced0_001.bundle,Reduced0_002.bundle,Reduced0_003.bundle,Reduced0_004.bundle,Reduced0_005.bundle,Reduced0_006.bundle,Reduced0_007.bundle,Reduced0_008.bundle,Reduced0_009.bundle,Reduced0_010.bundle,Reduced0_011.bundle,Reduced0_012.bundle,Reduced0_013.bundle,Reduced0_014.bundle]
theorem reducedPartOK00 : reducedPart00.all reducedChecked54=true := by
  simp only [reducedPart00,List.all_cons,List.all_nil,Reduced0_000.checkedBundle,Reduced0_001.checkedBundle,Reduced0_002.checkedBundle,Reduced0_003.checkedBundle,Reduced0_004.checkedBundle,Reduced0_005.checkedBundle,Reduced0_006.checkedBundle,Reduced0_007.checkedBundle,Reduced0_008.checkedBundle,Reduced0_009.checkedBundle,Reduced0_010.checkedBundle,Reduced0_011.checkedBundle,Reduced0_012.checkedBundle,Reduced0_013.checkedBundle,Reduced0_014.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.reducedPartOK00
