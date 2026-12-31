import ParentData51
namespace Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem parentCert05 : samePairs (parentPairs (makeFields parSpec05) bigParent par05) parPairs05=true := by native_decide
#print axioms parentCert05
end Stage51
