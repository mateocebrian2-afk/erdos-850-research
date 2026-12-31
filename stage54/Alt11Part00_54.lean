import ReducedCore54
import Alt11_000
import Alt11_001
import Alt11_002
import Alt11_003
import Alt11_004
import Alt11_005
import Alt11_006
import Alt11_007
import Alt11_008
import Alt11_009
import Alt11_010
import Alt11_011
import Alt11_012
import Alt11_013
import Alt11_014
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11Part00 : List ReducedBundle54 := [Alt11_000.bundle,Alt11_001.bundle,Alt11_002.bundle,Alt11_003.bundle,Alt11_004.bundle,Alt11_005.bundle,Alt11_006.bundle,Alt11_007.bundle,Alt11_008.bundle,Alt11_009.bundle,Alt11_010.bundle,Alt11_011.bundle,Alt11_012.bundle,Alt11_013.bundle,Alt11_014.bundle]
theorem alt11PartOK00 : alt11Part00.all reducedChecked54=true := by
  simp only [alt11Part00,List.all_cons,List.all_nil,Alt11_000.checkedBundle,Alt11_001.checkedBundle,Alt11_002.checkedBundle,Alt11_003.checkedBundle,Alt11_004.checkedBundle,Alt11_005.checkedBundle,Alt11_006.checkedBundle,Alt11_007.checkedBundle,Alt11_008.checkedBundle,Alt11_009.checkedBundle,Alt11_010.checkedBundle,Alt11_011.checkedBundle,Alt11_012.checkedBundle,Alt11_013.checkedBundle,Alt11_014.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.alt11PartOK00
