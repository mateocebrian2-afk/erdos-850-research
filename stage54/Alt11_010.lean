import ReducedCore54
namespace Stage54.Alt11_010
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def spec : Specs := [(2,[]),(2,[(5,2)]),(2,[]),(5,[(11,2),(41,6)]),(3,[(31,3),(61,2),(7,3),(13,2)]),(2,[(241,7),(17,3)]),(7,[(29,2),(43,3),(113,3),(337,10),(71,7),(211,2),(281,3),(421,2)]),(3,[(181,2),(127,3),(1009,11),(631,3),(2521,17),(19,2),(37,2),(73,5)]),(11,[(331,3),(661,2),(881,3),(991,6),(1321,13),(463,3),(617,3),(3697,5),(2311,3),(4621,2),(9241,13),(18481,13),(55441,38),(23,5),(67,2),(89,3),(199,3),(397,5)]),(2,[(5281,7),(673,5),(2017,5),(7393,5),(3361,22),(110881,69),(97,5),(353,3),(3169,7)]),(2,[(193,5),(577,5),(2113,5),(6337,10),(449,3),(20161,13)])]
def raw : RawPlan := buildRaw spec
def cases : List Case := Stage51.parse ("7,3168,139,547")
def bundle : ReducedBundle54 := ⟨221760,spec,cases⟩
theorem checked : cases.all (checkAny54 raw)=true := by native_decide
theorem checkedBundle : reducedChecked54 bundle=true := checked
#print axioms checkedBundle
end Stage54.Alt11_010
