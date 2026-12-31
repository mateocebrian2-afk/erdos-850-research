import ReducedCore54
import Alt11_075
import Alt11_076
import Alt11_077
import Alt11_078
import Alt11_079
import Alt11_080
import Alt11_081
import Alt11_082
import Alt11_083
import Alt11_084
import Alt11_085
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11Part05 : List ReducedBundle54 := [Alt11_075.bundle,Alt11_076.bundle,Alt11_077.bundle,Alt11_078.bundle,Alt11_079.bundle,Alt11_080.bundle,Alt11_081.bundle,Alt11_082.bundle,Alt11_083.bundle,Alt11_084.bundle,Alt11_085.bundle]
theorem alt11PartOK05 : alt11Part05.all reducedChecked54=true := by
  simp only [alt11Part05,List.all_cons,List.all_nil,Alt11_075.checkedBundle,Alt11_076.checkedBundle,Alt11_077.checkedBundle,Alt11_078.checkedBundle,Alt11_079.checkedBundle,Alt11_080.checkedBundle,Alt11_081.checkedBundle,Alt11_082.checkedBundle,Alt11_083.checkedBundle,Alt11_084.checkedBundle,Alt11_085.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.alt11PartOK05
