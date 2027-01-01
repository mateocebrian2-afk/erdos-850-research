import Coeff79

namespace Stage80
open Finset Stage79

/-- Missing orders when only residues 0 and 2 modulo u are retained. -/
def pairHoles80 (u m : ℕ) :=
  (range (u*m+3)).filter (fun k => k%u ≠ 0 ∧ k%u ≠ 2)

/-- The two columns of the interpolation sum, evaluated at x and z. -/
def pair80 (u m : ℕ) (x z : ℤ) :=
  ∑ j ∈ range (m+1),
    (coeff79 (u*m+2) (pairHoles80 u m) (u*j) +
      coeff79 (u*m+2) (pairHoles80 u m) (u*j+2)*x) * z^(m-j)

end Stage80
