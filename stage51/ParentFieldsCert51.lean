import ParentData51
namespace Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem smallFields720720 : (makeFields plan720720).all (fun (_,ls) => ls.all fieldOK)=true := by native_decide
#print axioms smallFields720720
theorem smallFields1081080 : (makeFields plan1081080).all (fun (_,ls) => ls.all fieldOK)=true := by native_decide
#print axioms smallFields1081080
end Stage51
