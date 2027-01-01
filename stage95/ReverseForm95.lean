import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorization.Basic

namespace Stage95
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

/-- Removing the double diagonal zero of the interpolation polynomial. -/
def reverseCore95 (x y : ℤ) :=
    (((((5)*x^12*y^0 +
    ((-46)*x^11*y^1 +
    (176)*x^10*y^2)) +
    ((-254)*x^9*y^3 +
    ((-76)*x^9*y^1 +
    (129)*x^8*y^4))) +
    (((36)*x^8*y^2 +
    ((194)*x^7*y^3 +
    (466)*x^7*y^1)) +
    ((-172)*x^6*y^4 +
    ((-1676)*x^6*y^2 +
    (-42)*x^5*y^5)))) +
    ((((2550)*x^5*y^3 +
    ((20)*x^4*y^6 +
    (-1691)*x^4*y^4)) +
    ((-474)*x^4*y^2 +
    ((-364)*x^3*y^5 +
    (1574)*x^3*y^3))) +
    (((1606)*x^2*y^6 +
    ((-2056)*x^2*y^4 +
    (10)*x^2*y^2)) +
    (((-1072)*x^1*y^7 +
    (1166)*x^1*y^5) +
    ((241)*x^0*y^8 +
    (-250)*x^0*y^6)))))

def reverseForm95 (x y : ℤ) := (y-x)^2*reverseCore95 x y

private theorem positiveAux (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < reverseCore95 (a+2) (a+2+b) := by
  have he : reverseCore95 (a+2) (a+2+b) =
    (((((((10)*a^12*b^0 +
    (60)*a^11*b^1) +
    ((240)*a^11*b^0 +
    (188)*a^10*b^2)) +
    (((1320)*a^10*b^1 +
    (2600)*a^10*b^0) +
    ((262)*a^9*b^3 +
    (3760)*a^9*b^2))) +
    ((((13000)*a^9*b^1 +
    (16800)*a^9*b^0) +
    ((129)*a^8*b^4 +
    (4716)*a^8*b^3)) +
    (((33306)*a^8*b^2 +
    (75600)*a^8*b^1) +
    ((72060)*a^8*b^0 +
    ((2064)*a^7*b^4 +
    (37214)*a^7*b^3))))) +
    (((((171936)*a^7*b^2 +
    (288240)*a^7*b^1) +
    ((216000)*a^7*b^0 +
    (14366)*a^6*b^4)) +
    (((168868)*a^6*b^3 +
    (572386)*a^6*b^2) +
    ((756000)*a^6*b^1 +
    (463640)*a^6*b^0))) +
    ((((78)*a^5*b^5 +
    (56808)*a^5*b^4) +
    ((485258)*a^5*b^3 +
    (1282968)*a^5*b^2)) +
    (((1390920)*a^5*b^1 +
    (717600)*a^5*b^0) +
    ((20)*a^4*b^6 +
    ((780)*a^4*b^5 +
    (139489)*a^4*b^4)))))) +
    ((((((914884)*a^4*b^3 +
    (1959302)*a^4*b^2) +
    ((1794000)*a^4*b^1 +
    (794410)*a^4*b^0)) +
    (((160)*a^3*b^6 +
    (3376)*a^3*b^5) +
    ((217480)*a^3*b^4 +
    (1130362)*a^3*b^3))) +
    ((((2011568)*a^3*b^2 +
    (1588820)*a^3*b^1) +
    ((613200)*a^3*b^0 +
    (1330)*a^2*b^6)) +
    (((7776)*a^2*b^5 +
    (209808)*a^2*b^4) +
    ((881308)*a^2*b^3 +
    ((1327930)*a^2*b^2 +
    (919800)*a^2*b^1))))) +
    (((((313200)*a^2*b^0 +
    (856)*a^1*b^7) +
    ((4040)*a^1*b^6 +
    (8978)*a^1*b^5)) +
    (((114176)*a^1*b^4 +
    (392856)*a^1*b^3) +
    ((508776)*a^1*b^2 +
    ((313200)*a^1*b^1 +
    (95040)*a^1*b^0)))) +
    ((((241)*a^0*b^8 +
    (1712)*a^0*b^7) +
    ((3470)*a^0*b^6 +
    (3876)*a^0*b^5)) +
    (((26736)*a^0*b^4 +
    (76176)*a^0*b^3) +
    ((85896)*a^0*b^2 +
    ((47520)*a^0*b^1 +
    (12960)*a^0*b^0))))))) := by
    unfold reverseCore95
    ring
  rw [he]
  positivity

theorem reversePositive95 {x y : ℤ} (hx : 2 ≤ x) (hxy : x < y) : 0 < reverseForm95 x y := by
  have ht := positiveAux (x-2) (y-x) (by omega) (by omega)
  rw [show x-2+2=x by ring, show x+(y-x)=y by ring] at ht
  exact mul_pos (pow_pos (sub_pos.mpr hxy) _) ht

end Stage95
