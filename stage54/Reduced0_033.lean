import ReducedCore54
namespace Stage54.Reduced0_033
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def spec : Specs := [(2,[]),(2,[(5,2)]),(2,[]),(5,[(11,2),(41,6)]),(3,[(31,3),(61,2),(7,3),(13,2)]),(11,[(23,5),(67,2),(89,3),(331,3),(661,2),(1321,13)]),(7,[(71,7),(211,2),(281,3),(421,2),(463,3),(617,3),(2311,3),(4621,2),(9241,13),(29,2),(43,3)]),(3,[(181,2),(631,3),(2521,17),(199,3),(397,5),(991,6),(19,2),(37,2),(73,5),(127,3)]),(13,[(131,2),(521,3),(911,17),(1171,2),(2341,7),(2731,3),(8191,17),(16381,2),(859,2),(2003,5),(3433,5),(6007,3),(8009,3),(36037,2),(72073,5),(2861,2),(8581,6),(20021,3),(25741,6),(51481,17),(120121,29),(180181,6),(53,2),(79,3),(157,5),(313,10),(547,2),(937,5),(1093,5),(6553,10)]),(2,[(241,7),(3121,7),(21841,11),(65521,17),(3697,5),(20593,5),(48049,17),(881,3),(18481,13),(55441,38),(17,3),(113,3),(337,10),(1009,11),(1873,10)])]
def raw : RawPlan := buildRaw spec
def cases : List Case := Stage51.parse ("5,13104,271,10783")
def bundle : ReducedBundle54 := ⟨720720,spec,cases⟩
theorem count : cases.length=1 := by native_decide
theorem checked : cases.all (checkAny54 raw)=true := by native_decide
theorem checkedBundle : reducedChecked54 bundle=true := checked
#print axioms checkedBundle
end Stage54.Reduced0_033
