import AuxData84
import Primes84

namespace Stage84

/-- The small raw search rejects every exceptional base. -/
theorem auxEval84 : primes84.all auxOK84 = true := by native_decide

end Stage84
#print axioms Stage84.auxEval84
