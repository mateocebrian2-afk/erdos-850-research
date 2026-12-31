import Scope29_53
import NativeGroup323
import NativeGroup324
import NativeGroup328
import NativeGroup330
import NativeGroup331
import NativeGroup332
namespace Stage53
open Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def entries29Part4 : List SpecScopeEntry := [
  ⟨(7,125405280,4324320,22),NativeGroup323.spec0,NativeGroup323.c0⟩,
  ⟨(7,125405280,4324320,0),NativeGroup324.spec0,NativeGroup324.c0⟩,
  ⟨(5,125405280,1441440,16),NativeGroup328.spec0,NativeGroup328.c0⟩,
  ⟨(5,125405280,1441440,74),NativeGroup330.spec0,NativeGroup330.c0⟩,
  ⟨(7,125405280,1441440,46),NativeGroup331.spec0,NativeGroup331.c0⟩,
  ⟨(7,125405280,1441440,17),NativeGroup332.spec0,NativeGroup332.c0⟩]
theorem checkSpec323 : excludedFast (buildRaw NativeGroup323.spec0) 128 NativeGroup323.c0=true := NativeGroup323.check0
theorem checkSpec324 : excludedFast (buildRaw NativeGroup324.spec0) 128 NativeGroup324.c0=true := NativeGroup324.check0
theorem checkSpec328 : excludedFast (buildRaw NativeGroup328.spec0) 128 NativeGroup328.c0=true := NativeGroup328.check0
theorem checkSpec330 : excludedFast (buildRaw NativeGroup330.spec0) 128 NativeGroup330.c0=true := NativeGroup330.check0
theorem checkSpec331 : excludedFast (buildRaw NativeGroup331.spec0) 128 NativeGroup331.c0=true := NativeGroup331.check0
theorem checkSpec332 : excludedFast (buildRaw NativeGroup332.spec0) 128 NativeGroup332.c0=true := NativeGroup332.check0
theorem checks29Part4 : entries29Part4.all (fun e => excludedFast (buildRaw e.spec) 128 e.c)=true := by
  simp only [entries29Part4,List.all_cons,List.all_nil,
    checkSpec323,
    checkSpec324,
    checkSpec328,
    checkSpec330,
    checkSpec331,
    checkSpec332,Bool.and_self]
end Stage53
#print axioms Stage53.checks29Part4
