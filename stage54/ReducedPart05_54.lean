import ReducedCore54
import Reduced0_075
import Reduced0_076
import Reduced0_077
import Reduced0_078
import Reduced0_079
import Reduced0_080
import Reduced0_081
import Reduced0_082
import Reduced0_083
import Reduced0_084
import Reduced0_085
import Reduced0_086
import Reduced0_087
import Reduced0_088
import Reduced0_089
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def reducedPart05 : List ReducedBundle54 := [Reduced0_075.bundle,Reduced0_076.bundle,Reduced0_077.bundle,Reduced0_078.bundle,Reduced0_079.bundle,Reduced0_080.bundle,Reduced0_081.bundle,Reduced0_082.bundle,Reduced0_083.bundle,Reduced0_084.bundle,Reduced0_085.bundle,Reduced0_086.bundle,Reduced0_087.bundle,Reduced0_088.bundle,Reduced0_089.bundle]
theorem reducedPartOK05 : reducedPart05.all reducedChecked54=true := by
  simp only [reducedPart05,List.all_cons,List.all_nil,Reduced0_075.checkedBundle,Reduced0_076.checkedBundle,Reduced0_077.checkedBundle,Reduced0_078.checkedBundle,Reduced0_079.checkedBundle,Reduced0_080.checkedBundle,Reduced0_081.checkedBundle,Reduced0_082.checkedBundle,Reduced0_083.checkedBundle,Reduced0_084.checkedBundle,Reduced0_085.checkedBundle,Reduced0_086.checkedBundle,Reduced0_087.checkedBundle,Reduced0_088.checkedBundle,Reduced0_089.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.reducedPartOK05
