import ParentData51
namespace Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem parentCert01 : samePairs (parentPairs (makeFields parSpec01) bigParent par01) parPairs01=true := by native_decide
#print axioms parentCert01
end Stage51
