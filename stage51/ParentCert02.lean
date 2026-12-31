import ParentData51
namespace Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem parentCert02 : samePairs (parentPairs (makeFields parSpec02) bigParent par02) parPairs02=true := by native_decide
#print axioms parentCert02
end Stage51
