import ReducedCore54
import Alt11_060
import Alt11_061
import Alt11_062
import Alt11_063
import Alt11_064
import Alt11_065
import Alt11_066
import Alt11_067
import Alt11_068
import Alt11_069
import Alt11_070
import Alt11_071
import Alt11_072
import Alt11_073
import Alt11_074
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11Part04 : List ReducedBundle54 := [Alt11_060.bundle,Alt11_061.bundle,Alt11_062.bundle,Alt11_063.bundle,Alt11_064.bundle,Alt11_065.bundle,Alt11_066.bundle,Alt11_067.bundle,Alt11_068.bundle,Alt11_069.bundle,Alt11_070.bundle,Alt11_071.bundle,Alt11_072.bundle,Alt11_073.bundle,Alt11_074.bundle]
theorem alt11PartOK04 : alt11Part04.all reducedChecked54=true := by
  simp only [alt11Part04,List.all_cons,List.all_nil,Alt11_060.checkedBundle,Alt11_061.checkedBundle,Alt11_062.checkedBundle,Alt11_063.checkedBundle,Alt11_064.checkedBundle,Alt11_065.checkedBundle,Alt11_066.checkedBundle,Alt11_067.checkedBundle,Alt11_068.checkedBundle,Alt11_069.checkedBundle,Alt11_070.checkedBundle,Alt11_071.checkedBundle,Alt11_072.checkedBundle,Alt11_073.checkedBundle,Alt11_074.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.alt11PartOK04
