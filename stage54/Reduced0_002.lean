import ReducedCore54
namespace Stage54.Reduced0_002
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def spec : Specs := [(2,[]),(2,[(5,2)]),(2,[]),(2,[(17,3)]),(3,[(7,3),(13,2)]),(5,[(11,2),(31,3),(41,6),(61,2),(241,7)]),(7,[(113,3),(337,10),(71,7),(211,2),(281,3),(421,2),(29,2),(43,3)]),(13,[(53,2),(79,3),(157,5),(313,10),(547,2),(1093,5),(131,2),(521,3),(911,17),(2731,3),(3121,7),(21841,11)]),(11,[(3697,5),(331,3),(661,2),(1321,13),(2311,3),(4621,2),(9241,13),(881,3),(18481,13),(859,2),(2003,5),(3433,5),(6007,3),(8009,3),(48049,17),(2861,2),(8581,6),(20021,3),(120121,29),(23,5),(67,2),(89,3),(463,3),(617,3)])]
def raw : RawPlan := buildRaw spec
def cases : List Case := Stage51.parse ("7,1848,181,1021")
def bundle : ReducedBundle54 := ⟨240240,spec,cases⟩
theorem count : cases.length=1 := by native_decide
theorem checked : cases.all (checkAny54 raw)=true := by native_decide
theorem checkedBundle : reducedChecked54 bundle=true := checked
#print axioms checkedBundle
end Stage54.Reduced0_002
