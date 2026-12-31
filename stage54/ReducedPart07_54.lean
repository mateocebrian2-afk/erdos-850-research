import ReducedCore54
import Reduced1_014
import Reduced1_015
import Reduced1_016
import Reduced1_017
import Reduced1_018
import Reduced1_019
import Reduced1_020
import Reduced1_021
import Reduced1_022
import Reduced1_023
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def reducedPart07 : List ReducedBundle54 := [Reduced1_014.bundle,Reduced1_015.bundle,Reduced1_016.bundle,Reduced1_017.bundle,Reduced1_018.bundle,Reduced1_019.bundle,Reduced1_020.bundle,Reduced1_021.bundle,Reduced1_022.bundle,Reduced1_023.bundle]
theorem reducedPartOK07 : reducedPart07.all reducedChecked54=true := by
  simp only [reducedPart07,List.all_cons,List.all_nil,Reduced1_014.checkedBundle,Reduced1_015.checkedBundle,Reduced1_016.checkedBundle,Reduced1_017.checkedBundle,Reduced1_018.checkedBundle,Reduced1_019.checkedBundle,Reduced1_020.checkedBundle,Reduced1_021.checkedBundle,Reduced1_022.checkedBundle,Reduced1_023.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.reducedPartOK07
