import ReducedCore54
namespace Stage54.Alt11_013
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def spec : Specs := [(2,[]),(2,[(5,2)]),(2,[]),(2,[(17,3)]),(2,[]),(3,[(13,2),(97,5),(7,3)]),(2,[(193,5)]),(3,[(37,2),(73,5),(577,5),(19,2)]),(7,[(29,2),(113,3),(337,10),(1009,11),(673,5),(2017,5),(449,3),(43,3),(127,3)]),(5,[(61,2),(181,2),(421,2),(41,6),(281,3),(2521,17),(241,7),(3361,22),(20161,13),(11,2),(31,3),(71,7),(211,2),(631,3)]),(11,[(397,5),(661,2),(4621,2),(89,3),(617,3),(1321,13),(9241,13),(881,3),(3697,5),(18481,13),(55441,38),(353,3),(3169,7),(5281,7),(7393,5),(2113,5),(6337,10),(110881,69),(23,5),(67,2),(199,3),(331,3),(463,3),(991,6),(2311,3)])]
def raw : RawPlan := buildRaw spec
def cases : List Case := Stage51.parse ("7,6930,67,3103;7,6930,59,2819;7,6930,23,3917")
def bundle : ReducedBundle54 := ⟨221760,spec,cases⟩
theorem checked : cases.all (checkAny54 raw)=true := by native_decide
theorem checkedBundle : reducedChecked54 bundle=true := checked
#print axioms checkedBundle
end Stage54.Alt11_013
