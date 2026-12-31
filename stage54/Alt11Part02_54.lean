import ReducedCore54
import Alt11_030
import Alt11_031
import Alt11_032
import Alt11_033
import Alt11_034
import Alt11_035
import Alt11_036
import Alt11_037
import Alt11_038
import Alt11_039
import Alt11_040
import Alt11_041
import Alt11_042
import Alt11_043
import Alt11_044
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11Part02 : List ReducedBundle54 := [Alt11_030.bundle,Alt11_031.bundle,Alt11_032.bundle,Alt11_033.bundle,Alt11_034.bundle,Alt11_035.bundle,Alt11_036.bundle,Alt11_037.bundle,Alt11_038.bundle,Alt11_039.bundle,Alt11_040.bundle,Alt11_041.bundle,Alt11_042.bundle,Alt11_043.bundle,Alt11_044.bundle]
theorem alt11PartOK02 : alt11Part02.all reducedChecked54=true := by
  simp only [alt11Part02,List.all_cons,List.all_nil,Alt11_030.checkedBundle,Alt11_031.checkedBundle,Alt11_032.checkedBundle,Alt11_033.checkedBundle,Alt11_034.checkedBundle,Alt11_035.checkedBundle,Alt11_036.checkedBundle,Alt11_037.checkedBundle,Alt11_038.checkedBundle,Alt11_039.checkedBundle,Alt11_040.checkedBundle,Alt11_041.checkedBundle,Alt11_042.checkedBundle,Alt11_043.checkedBundle,Alt11_044.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.alt11PartOK02
