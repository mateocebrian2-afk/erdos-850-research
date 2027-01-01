import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Stage95

def f95 (a b h : ℤ) : ℤ :=
  a^8 - 8*a^7*b + 20*a^6*b^2 - 8*a^6*b*h - 20*a^5*b^3 + 30*a^5*b^2*h
  - 6*a^5*b*h^2 - 50*a^4*b^3*h + 20*a^4*b^2*h^2 - 68*a^3*b^3*h^2
  - 12*a^3*b^2*h^3 + 17*a^2*b^4*h^2 - 18*a^2*b^3*h^3 - 7*a^2*b^2*h^4
  - 6*a*b^5*h^2 + 2*a*b^4*h^3 + b^6*h^2

def j95 (a b h : ℤ) : ℤ :=
  2*a^5 + 5*a^4*h + 10*a^2*b*h^2 - 9*a*b^2*h^2 + a*b*h^3 + 3*b^3*h^2

theorem flipF95 (a b h : ℤ) : f95 (a+h) (b+h) (-h) = f95 a b h := by
  unfold f95
  ring

theorem flipJ95 (a b h : ℤ) : j95 (a+h) (b+h) (-h) = j95 a b h := by
  unfold j95
  ring

end Stage95
