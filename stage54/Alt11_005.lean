import ReducedCore54
namespace Stage54.Alt11_005
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def spec : Specs := [(2,[]),(2,[(5,2)]),(2,[]),(2,[(17,3)]),(3,[(7,3),(13,2)]),(7,[(29,2),(43,3),(113,3),(337,10)]),(5,[(71,7),(211,2),(281,3),(421,2),(11,2),(31,3),(41,6),(61,2),(241,7)]),(11,[(23,5),(67,2),(89,3),(331,3),(661,2),(881,3),(1321,13),(463,3),(617,3),(2311,3),(3697,5),(4621,2),(9241,13),(18481,13)]),(3,[(127,3),(631,3),(1009,11),(2521,17),(199,3),(397,5),(991,6),(55441,38),(19,2),(37,2),(73,5),(181,2)]),(2,[(673,5),(2017,5),(3361,22),(353,3),(3169,7),(5281,7),(7393,5),(110881,69),(97,5)]),(2,[(193,5),(577,5),(449,3),(20161,13),(2113,5),(6337,10)])]
def raw : RawPlan := buildRaw spec
def cases : List Case := Stage51.parse ("5,1440,359,1079;5,1440,17,593;7,1440,103,727")
def bundle : ReducedBundle54 := ⟨221760,spec,cases⟩
theorem checked : cases.all (checkAny54 raw)=true := by native_decide
theorem checkedBundle : reducedChecked54 bundle=true := checked
#print axioms checkedBundle
end Stage54.Alt11_005
