import ParentData51
namespace Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem parentCert03 : samePairs (parentPairs (makeFields parSpec03) bigParent par03) parPairs03=true := by native_decide
#print axioms parentCert03
end Stage51
