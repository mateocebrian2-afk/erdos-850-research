import ReducedCore54
import Reduced0_045
import Reduced0_046
import Reduced0_047
import Reduced0_048
import Reduced0_049
import Reduced0_050
import Reduced0_051
import Reduced0_052
import Reduced0_053
import Reduced0_054
import Reduced0_055
import Reduced0_056
import Reduced0_057
import Reduced0_058
import Reduced0_059
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def reducedPart03 : List ReducedBundle54 := [Reduced0_045.bundle,Reduced0_046.bundle,Reduced0_047.bundle,Reduced0_048.bundle,Reduced0_049.bundle,Reduced0_050.bundle,Reduced0_051.bundle,Reduced0_052.bundle,Reduced0_053.bundle,Reduced0_054.bundle,Reduced0_055.bundle,Reduced0_056.bundle,Reduced0_057.bundle,Reduced0_058.bundle,Reduced0_059.bundle]
theorem reducedPartOK03 : reducedPart03.all reducedChecked54=true := by
  simp only [reducedPart03,List.all_cons,List.all_nil,Reduced0_045.checkedBundle,Reduced0_046.checkedBundle,Reduced0_047.checkedBundle,Reduced0_048.checkedBundle,Reduced0_049.checkedBundle,Reduced0_050.checkedBundle,Reduced0_051.checkedBundle,Reduced0_052.checkedBundle,Reduced0_053.checkedBundle,Reduced0_054.checkedBundle,Reduced0_055.checkedBundle,Reduced0_056.checkedBundle,Reduced0_057.checkedBundle,Reduced0_058.checkedBundle,Reduced0_059.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.reducedPartOK03
