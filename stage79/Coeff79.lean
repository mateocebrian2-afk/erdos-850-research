import Mathlib.Tactic

namespace Stage79
open Finset

/-- Coefficients obtained by applying the Euler operators with indices in A
    to the binomial polynomial (X-1)^K. -/
def coeff79 (K : ℕ) (A : Finset ℕ) (k : ℕ) : ℤ :=
  (-1:ℤ)^(K-k) * (K.choose k:ℤ) * ∏ h ∈ A, ((k:ℤ)-h)

end Stage79

#print axioms Stage79.coeff79
