import ReducedCore54
import Reduced0_015
import Reduced0_016
import Reduced0_017
import Reduced0_018
import Reduced0_019
import Reduced0_020
import Reduced0_021
import Reduced0_022
import Reduced0_023
import Reduced0_024
import Reduced0_025
import Reduced0_026
import Reduced0_027
import Reduced0_028
import Reduced0_029
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def reducedPart01 : List ReducedBundle54 := [Reduced0_015.bundle,Reduced0_016.bundle,Reduced0_017.bundle,Reduced0_018.bundle,Reduced0_019.bundle,Reduced0_020.bundle,Reduced0_021.bundle,Reduced0_022.bundle,Reduced0_023.bundle,Reduced0_024.bundle,Reduced0_025.bundle,Reduced0_026.bundle,Reduced0_027.bundle,Reduced0_028.bundle,Reduced0_029.bundle]
theorem reducedPartOK01 : reducedPart01.all reducedChecked54=true := by
  simp only [reducedPart01,List.all_cons,List.all_nil,Reduced0_015.checkedBundle,Reduced0_016.checkedBundle,Reduced0_017.checkedBundle,Reduced0_018.checkedBundle,Reduced0_019.checkedBundle,Reduced0_020.checkedBundle,Reduced0_021.checkedBundle,Reduced0_022.checkedBundle,Reduced0_023.checkedBundle,Reduced0_024.checkedBundle,Reduced0_025.checkedBundle,Reduced0_026.checkedBundle,Reduced0_027.checkedBundle,Reduced0_028.checkedBundle,Reduced0_029.checkedBundle,Bool.and_self]
end Stage54
#print axioms Stage54.reducedPartOK01
