import ReducedCore54
import Reduced0_030
import Reduced0_031
import Reduced0_032
import Reduced0_033
import Reduced0_034
import Reduced0_035
import Reduced0_036
import Reduced0_037
import Reduced0_038
import Reduced0_039
import Reduced0_040
import Reduced0_041
import Reduced0_042
import Reduced0_043
import Reduced0_044
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def reducedPart02 : List ReducedBundle54 := [Reduced0_030.bundle,Reduced0_031.bundle,Reduced0_032.bundle,Reduced0_033.bundle,Reduced0_034.bundle,Reduced0_035.bundle,Reduced0_036.bundle,Reduced0_037.bundle,Reduced0_038.bundle,Reduced0_039.bundle,Reduced0_040.bundle,Reduced0_041.bundle,Reduced0_042.bundle,Reduced0_043.bundle,Reduced0_044.bundle]
theorem reducedPartOK02 : reducedPart02.all reducedChecked54=true := by
  simp only [reducedPart02,List.all_cons,List.all_nil,Reduced0_030.checkedBundle,Reduced0_031.checkedBundle,Reduced0_032.checkedBundle,Reduced0_033.checkedBundle,Reduced0_034.checkedBundle,Reduced0_035.checkedBundle,Reduced0_036.checkedBundle,Reduced0_037.checkedBundle,Reduced0_038.checkedBundle,Reduced0_039.checkedBundle,Reduced0_040.checkedBundle,Reduced0_041.checkedBundle,Reduced0_042.checkedBundle,Reduced0_043.checkedBundle,Reduced0_044.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.reducedPartOK02
