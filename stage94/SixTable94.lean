import Box93

namespace Stage94
open private Stage93.screen from Box93

/-- CRT classes for 3^16 k = ±1 mod 2^16 and 3^16 k < (7573500·36)^2. -/
theorem sixTable94 :
    (List.range 26350).all (fun n =>
      Stage93.screen 6 3 27 (65536*n + 47297) &&
      Stage93.screen 6 3 27 (65536*n + 18239)) = true := by native_decide
end Stage94
#print axioms Stage94.sixTable94
