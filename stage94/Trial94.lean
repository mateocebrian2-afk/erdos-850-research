import Init
/-! Fast trial division and cofactor search with no dependency on Mathlib.
    Both time limits fail closed. The code only proposes a sufficient check.
    TrialSound94 proves its correctness. -/
namespace Stage94

def trial94 : Nat → Nat → Nat → Option (List Nat)
 | 0, _, _ => none
 | f+1, n, d =>
     if n ≤ 1 then some [] else
     if n < d*d then some [n] else
     if n%d == 0 then (trial94 f (n/d) d).map (List.insert d)
     else trial94 f n (d+1)

def reject94 (e b k m : Nat) : Bool :=
  b*m > 7573500*e^3 || b*m+1 < 2^27 ||
    (e*(b*m+1)^5 % (e*b^5*k+1) != 0 && e*(b*m-1)^5 % (e*b^5*k-1) != 0)

def walk94 (e b k : Nat) : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | _+1, [], m => reject94 e b k m
  | n+1, p::ps, m =>
    (7573500*e^3 < b*m) || (walk94 e b k n ps m && walk94 e b k n (p::ps) (m*p))

def sieve94 (e b k : Nat) : Bool :=
  e*b^5*k+1 < 2^54 ||
    match trial94 2600 k 2 with
    | none => false
    | some ps => walk94 e b k 32 ps.reverse (ps.foldr (· * ·) 1)

def table94 (e b : Nat) : Bool :=
  (List.range (7573500^2*e^6 / (e*b^5) + 1)).all (sieve94 e b)

end Stage94
