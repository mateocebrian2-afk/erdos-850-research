import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorization.Basic

namespace Stage90
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- Centered auxiliary polynomial for one-sided fifth powers. -/
def growthForm90 (x y : ℤ) : ℤ :=
  -13*x^17 + 1020*x^15 - 6460*x^14*y + 14280*x^13*y^2 + 18564*x^12*y - 216580*x^11*y^2 + 437580*x^10*y^3 + 291720*x^10*y - 364650*x^9*y^4 - 1166880*x^9*y^2 + 2285140*x^8*y^3 - 2187900*x^7*y^4 - 350064*x^7*y^2 + 1392300*x^6*y^5 + 742560*x^6*y^3 - 1361360*x^5*y^4 - 464100*x^4*y^5 + 1113840*x^4*y^3 + 994500*x^3*y^6 - 1219920*x^3*y^4 - 2065500*x^2*y^7 + 3573400*x^2*y^5 - 1454112*x^2*y^3 + 1893375*x*y^8 - 3610800*x*y^6 + 1709520*x*y^4 - 592500*y^7 + 1163280*y^5 - 570240*y^3

end Stage90
