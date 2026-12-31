import ReducedCore54
namespace Stage54.Alt11_012
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def spec : Specs := [(2,[]),(2,[(5,2)]),(2,[]),(2,[(17,3)]),(3,[(7,3),(13,2)]),(5,[(11,2),(31,3),(41,6),(61,2),(241,7)]),(2,[(97,5)]),(7,[(113,3),(337,10),(673,5),(71,7),(211,2),(281,3),(421,2),(3361,22),(29,2),(43,3)]),(3,[(1009,11),(2017,5),(181,2),(631,3),(2521,17),(19,2),(37,2),(73,5),(127,3)]),(11,[(3697,5),(353,3),(3169,7),(7393,5),(331,3),(661,2),(991,6),(1321,13),(2311,3),(4621,2),(9241,13),(881,3),(18481,13),(55441,38),(5281,7),(110881,69),(23,5),(67,2),(89,3),(199,3),(397,5),(463,3),(617,3)]),(2,[(193,5),(449,3),(577,5),(2113,5),(6337,10),(20161,13)])]
def raw : RawPlan := buildRaw spec
def cases : List Case := Stage51.parse ("5,5544,23,5303;7,5544,19,1459;7,5544,13,853")
def bundle : ReducedBundle54 := ⟨221760,spec,cases⟩
theorem checked : cases.all (checkAny54 raw)=true := by native_decide
theorem checkedBundle : reducedChecked54 bundle=true := checked
#print axioms checkedBundle
end Stage54.Alt11_012
