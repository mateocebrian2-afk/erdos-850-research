import ReducedCore54
namespace Stage54.Alt11_007
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def spec : Specs := [(2,[]),(2,[(5,2)]),(2,[]),(2,[(17,3)]),(2,[]),(11,[(23,5),(89,3),(353,3)]),(3,[(97,5),(67,2),(7,3),(13,2)]),(5,[(241,7),(331,3),(661,2),(1321,13),(881,3),(5281,7),(11,2),(31,3),(41,6),(61,2)]),(7,[(113,3),(337,10),(673,5),(3361,22),(463,3),(617,3),(2311,3),(4621,2),(9241,13),(3697,5),(18481,13),(7393,5),(29,2),(43,3),(71,7),(211,2),(281,3),(421,2)]),(3,[(1009,11),(2017,5),(199,3),(397,5),(991,6),(55441,38),(3169,7),(110881,69),(19,2),(37,2),(73,5),(127,3),(181,2),(631,3),(2521,17)]),(2,[(193,5),(449,3),(577,5),(20161,13),(2113,5),(6337,10)])]
def raw : RawPlan := buildRaw spec
def cases : List Case := Stage51.parse ("7,2520,109,1549")
def bundle : ReducedBundle54 := ⟨221760,spec,cases⟩
theorem checked : cases.all (checkAny54 raw)=true := by native_decide
theorem checkedBundle : reducedChecked54 bundle=true := checked
#print axioms checkedBundle
end Stage54.Alt11_007
