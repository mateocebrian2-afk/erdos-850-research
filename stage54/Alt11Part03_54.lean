import ReducedCore54
import Alt11_045
import Alt11_046
import Alt11_047
import Alt11_048
import Alt11_049
import Alt11_050
import Alt11_051
import Alt11_052
import Alt11_053
import Alt11_054
import Alt11_055
import Alt11_056
import Alt11_057
import Alt11_058
import Alt11_059
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11Part03 : List ReducedBundle54 := [Alt11_045.bundle,Alt11_046.bundle,Alt11_047.bundle,Alt11_048.bundle,Alt11_049.bundle,Alt11_050.bundle,Alt11_051.bundle,Alt11_052.bundle,Alt11_053.bundle,Alt11_054.bundle,Alt11_055.bundle,Alt11_056.bundle,Alt11_057.bundle,Alt11_058.bundle,Alt11_059.bundle]
theorem alt11PartOK03 : alt11Part03.all reducedChecked54=true := by
  simp only [alt11Part03,List.all_cons,List.all_nil,Alt11_045.checkedBundle,Alt11_046.checkedBundle,Alt11_047.checkedBundle,Alt11_048.checkedBundle,Alt11_049.checkedBundle,Alt11_050.checkedBundle,Alt11_051.checkedBundle,Alt11_052.checkedBundle,Alt11_053.checkedBundle,Alt11_054.checkedBundle,Alt11_055.checkedBundle,Alt11_056.checkedBundle,Alt11_057.checkedBundle,Alt11_058.checkedBundle,Alt11_059.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.alt11PartOK03
