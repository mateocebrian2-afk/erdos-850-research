import Engine84
import Sieve83
import FieldData84
namespace Stage84
open Stage83

def prepare84 (A D N : Nat) : List Field84 :=
  (data84 N).filterMap fun z =>
    let E := make84 A D z.1 z.2
    if z.2%z.1 != 0 && verified84 z.1 E.F.G E.I then some E else none

/-- The first coordinate of the reusable row is now B, the normalized m. -/
def accept84 (N D : Nat) (fs : List Field84) (x : Row83) : Bool :=
  x.u%2 == 0 && x.u%3 != 0 && (N%8 != 0 || x.u%8 != 6) &&
  x.d%(Nat.gcd D (N/6)) == 1%(Nat.gcd D (N/6)) &&
  decide (Nat.gcd x.d (N/6) ≤ 100) &&
  fs.all (fun F => pass84 F x.d x.r x.u)

def step84 (A D M f : Nat) (xs : List Row83) : List Row83 :=
  let fs := prepare84 A D (M*f)
  xs.flatMap fun x => (expand83 M f x).filter (accept84 (M*f) D fs)

def rows84 (A D : Nat) : List Row83 :=
  let s := step84 A D 6 6 seed83
  let s := step84 A D 36 5 s
  let s := step84 A D 180 2 s
  let s := step84 A D 360 7 s
  let s := step84 A D 2520 2 s
  let s := step84 A D 5040 3 s
  let s := step84 A D 15120 11 s
  let s := step84 A D 166320 2 s
  let s := step84 A D 332640 2 s
  let s := step84 A D 665280 2 s
  s.filter fun x => x.u%8 != 4 || x.u%32 == 4 || (A == 5 && x.u%32 == 12)

def empty84 (A D : Nat) : Bool := (rows84 A D).isEmpty

end Stage84
