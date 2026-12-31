import ReducedCore54
import Alt11_015
import Alt11_016
import Alt11_017
import Alt11_018
import Alt11_019
import Alt11_020
import Alt11_021
import Alt11_022
import Alt11_023
import Alt11_024
import Alt11_025
import Alt11_026
import Alt11_027
import Alt11_028
import Alt11_029
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def alt11Part01 : List ReducedBundle54 := [Alt11_015.bundle,Alt11_016.bundle,Alt11_017.bundle,Alt11_018.bundle,Alt11_019.bundle,Alt11_020.bundle,Alt11_021.bundle,Alt11_022.bundle,Alt11_023.bundle,Alt11_024.bundle,Alt11_025.bundle,Alt11_026.bundle,Alt11_027.bundle,Alt11_028.bundle,Alt11_029.bundle]
theorem alt11PartOK01 : alt11Part01.all reducedChecked54=true := by
  simp only [alt11Part01,List.all_cons,List.all_nil,Alt11_015.checkedBundle,Alt11_016.checkedBundle,Alt11_017.checkedBundle,Alt11_018.checkedBundle,Alt11_019.checkedBundle,Alt11_020.checkedBundle,Alt11_021.checkedBundle,Alt11_022.checkedBundle,Alt11_023.checkedBundle,Alt11_024.checkedBundle,Alt11_025.checkedBundle,Alt11_026.checkedBundle,Alt11_027.checkedBundle,Alt11_028.checkedBundle,Alt11_029.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.alt11PartOK01
