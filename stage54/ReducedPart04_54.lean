import ReducedCore54
import Reduced0_060
import Reduced0_061
import Reduced0_062
import Reduced0_063
import Reduced0_064
import Reduced0_065
import Reduced0_066
import Reduced0_067
import Reduced0_068
import Reduced0_069
import Reduced0_070
import Reduced0_071
import Reduced0_072
import Reduced0_073
import Reduced0_074
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def reducedPart04 : List ReducedBundle54 := [Reduced0_060.bundle,Reduced0_061.bundle,Reduced0_062.bundle,Reduced0_063.bundle,Reduced0_064.bundle,Reduced0_065.bundle,Reduced0_066.bundle,Reduced0_067.bundle,Reduced0_068.bundle,Reduced0_069.bundle,Reduced0_070.bundle,Reduced0_071.bundle,Reduced0_072.bundle,Reduced0_073.bundle,Reduced0_074.bundle]
theorem reducedPartOK04 : reducedPart04.all reducedChecked54=true := by
  simp only [reducedPart04,List.all_cons,List.all_nil,Reduced0_060.checkedBundle,Reduced0_061.checkedBundle,Reduced0_062.checkedBundle,Reduced0_063.checkedBundle,Reduced0_064.checkedBundle,Reduced0_065.checkedBundle,Reduced0_066.checkedBundle,Reduced0_067.checkedBundle,Reduced0_068.checkedBundle,Reduced0_069.checkedBundle,Reduced0_070.checkedBundle,Reduced0_071.checkedBundle,Reduced0_072.checkedBundle,Reduced0_073.checkedBundle,Reduced0_074.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.reducedPartOK04
