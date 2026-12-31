import ParentData51
namespace Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem parentCert04 : samePairs (parentPairs (makeFields parSpec04) bigParent par04) parPairs04=true := by native_decide
#print axioms parentCert04
end Stage51
