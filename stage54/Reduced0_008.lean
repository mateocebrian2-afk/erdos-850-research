import ReducedCore54
namespace Stage54.Reduced0_008
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def spec : Specs := [(2,[]),(2,[(5,2)]),(2,[]),(3,[(7,3),(13,2)]),(7,[(29,2),(43,3)]),(5,[(71,7),(211,2),(281,3),(421,2),(11,2),(31,3),(41,6),(61,2)]),(3,[(127,3),(631,3),(2521,17),(19,2),(37,2),(73,5),(181,2)]),(13,[(53,2),(79,3),(131,2),(157,5),(313,10),(521,3),(937,5),(1171,2),(2341,7),(547,2),(911,17),(1093,5),(2731,3),(6553,10),(8191,17),(16381,2)]),(11,[(463,3),(617,3),(2311,3),(4621,2),(9241,13),(859,2),(2861,2),(3433,5),(8581,6),(25741,6),(51481,17),(2003,5),(6007,3),(8009,3),(20021,3),(36037,2),(72073,5),(120121,29),(180181,6),(23,5),(67,2),(89,3),(199,3),(331,3),(397,5),(661,2),(991,6),(1321,13)])]
def raw : RawPlan := buildRaw spec
def cases : List Case := Stage51.parse ("5,3960,523,3907;7,3960,203,1307;7,3960,119,599;7,3960,329,1649;5,3960,227,3803;5,3960,181,2341;5,3960,139,1339;7,3960,353,617;5,3960,287,2663;7,3960,487,1423")
def bundle : ReducedBundle54 := ⟨360360,spec,cases⟩
theorem count : cases.length=10 := by native_decide
theorem checked : cases.all (checkAny54 raw)=true := by native_decide
theorem checkedBundle : reducedChecked54 bundle=true := checked
#print axioms checkedBundle
end Stage54.Reduced0_008
