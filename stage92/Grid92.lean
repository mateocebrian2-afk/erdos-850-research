import Init

namespace Stage92

/- The search proposes short congruence certificates. None of the candidate
   generators need to be trusted as number-theoretic algorithms. The bound
   on the first column and all residues are checked inside the predicates. -/

private def steps (q : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
 | 0, _, _, _, _ => 0
 | fuel+1, u, v, s, t =>
    if v ≤ 1 then t else
    let r := u%v
    let e := s+(u/v)*t
    if r ≤ 1 then q-e else
    steps q fuel r (v%r) e (t+(v/r)*e)

def shortCandidate (A q : Nat) := steps q 32 q (A%q) 0 1

def longCandidate (A q : Nat) := steps q 512 q (A%q) 0 1

/-- Neither sign of distance one or two can occur for any multiplier ≤ K. -/
def valid92 (A q h K : Nat) : Bool :=
  (A%q)*h%q == 1 && decide (K<h%q) && decide (h%q + K < q) &&
    decide (K<(2*h)%q) && decide ((2*h)%q + K < q)

def cap92 (a b : Nat) := if a = 4 then 1 else b-1
def top92 (a b : Nat) := 7573500^2 * (a*b*cap92 a b)^6
def exact92 (a b : Nat) := top92 a b / a^21
def rough92 (a : Nat) := 7573500^2 / a^3

def cell92 (a A K b : Nat) : Bool :=
  a.gcd b != 1 ||
  valid92 A (b^2) (shortCandidate A (b^2)) K ||
  valid92 A (b^21) (longCandidate A (b^21)) (exact92 a b)

private def cutoff92 (a : Nat) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | n+1, l, r =>
    let m := (l+r)/2
    if 7573500^2 * (a*m*m)^6 < a^21 then cutoff92 a n m r
    else cutoff92 a n l m

def start92 (a : Nat) := cutoff92 a 17 1 a

def row92 (a : Nat) : Bool :=
  let t := start92 a
  let A := a^21
  let K := rough92 a
  (t == 1 || decide (7573500^2 * (a*t*t)^6 < A)) &&
    (List.range' (t+1) (a-(t+1))).all (cell92 a A K)

def grid92 (first len : Nat) : Bool := (List.range' first len).all row92

end Stage92
