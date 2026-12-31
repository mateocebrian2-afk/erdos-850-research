import ParentData51
import FullCoverage50
namespace Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def chartOfLift (t : Lift) : Stage50.Chart :=
  let M := t.m*t.k
  (t.child.u,M,t.child.A,t.child.S%(M/t.child.A))

def chartOfParent (c : Case) : Stage50.Chart :=
  (c.u,8648640,c.A,c.S%(8648640/c.A))

def allLifts : List (List (Nat × Nat) × Lift) :=
  lifts00++lifts01++lifts02++lifts03++lifts04++lifts05++lifts06++
  lifts07++lifts08++lifts09++lifts10++lifts11++lifts12

def allParents : List Case :=
  [par00,par01,par02,par03,par04,par05,par06,par07,par08,par09,par10,par11,par12]

theorem parentCoverage :
    Stage50.sameSet (allParents.map chartOfParent) Stage50.extra=true := by native_decide

theorem liftCoverage :
    Stage50.sameSet (allLifts.map (fun t => chartOfLift t.2)) Stage50.extras17=true := by native_decide

theorem liftCount : allLifts.length=234 := by native_decide
end Stage51
#print axioms Stage51.parentCoverage
#print axioms Stage51.liftCoverage
#print axioms Stage51.liftCount
