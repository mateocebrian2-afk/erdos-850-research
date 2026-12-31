import ReducedCore54
namespace Stage54.Alt11_003
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def spec : Specs := [(2,[]),(2,[(5,2)]),(2,[]),(5,[(11,2),(41,6)]),(3,[(31,3),(61,2),(7,3),(13,2)]),(11,[(23,5),(67,2),(89,3),(331,3),(661,2),(1321,13)]),(7,[(71,7),(211,2),(281,3),(421,2),(463,3),(617,3),(2311,3),(4621,2),(9241,13),(29,2),(43,3)]),(2,[(241,7),(3697,5),(881,3),(18481,13),(17,3),(113,3),(337,10)]),(3,[(181,2),(631,3),(2521,17),(199,3),(397,5),(991,6),(55441,38),(19,2),(37,2),(73,5),(127,3),(1009,11)]),(2,[(3361,22),(353,3),(3169,7),(7393,5),(5281,7),(110881,69),(97,5),(673,5),(2017,5)])]
def raw : RawPlan := buildRaw spec
def cases : List Case := Stage51.parse ("5,2016,61,661;5,2016,1,1;5,2016,131,1739;5,2016,71,1079;5,2016,31,1951;5,2016,145,1585;7,2016,173,1445")
def bundle : ReducedBundle54 := ⟨110880,spec,cases⟩
theorem checked : cases.all (checkAny54 raw)=true := by native_decide
theorem checkedBundle : reducedChecked54 bundle=true := checked
#print axioms checkedBundle
end Stage54.Alt11_003
