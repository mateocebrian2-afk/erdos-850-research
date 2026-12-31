import Audit60_00
import Audit60_01
import Audit60_02
import Audit60_03
import Audit60_04
import Audit60_05
import Audit60_06
import Audit60_07
import Audit60_08
import Audit60_09
import Audit60_10
import Audit60_11
import Audit60_12
import Audit60_13
namespace Stage60
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def allParents60 : List Parent := parents0 ++ parents1 ++ parents2 ++ parents3 ++ parents4 ++ parents5 ++ parents6 ++ parents7 ++ parents8 ++ parents9 ++ parents10 ++ parents11 ++ parents12 ++ parents13

theorem uniqueParents60 :
    allParents60.length=1302 ∧
    (allParents60.map (fun p => (p.u,p.A,p.z))).eraseDups.length=1302 := by native_decide
def counts60 (status : Nat) : Nat :=
  (allParents60.flatMap Parent.rows).countP (fun c => c.status==status)
theorem exactCoverage60 :
    (allParents60.flatMap Parent.rows).length=18228 ∧
    counts60 0=17988 ∧ counts60 1=32 ∧ counts60 2=208 := by native_decide
#print axioms Stage60.uniqueParents60
#print axioms Stage60.exactCoverage60
end Stage60
