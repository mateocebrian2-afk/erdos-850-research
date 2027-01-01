import Trial94

namespace Stage95

def radStep95 (n : Nat) : Nat :=
  match Stage94.trial94 3000 n 2 with
  | none => 0
  | some l => l.foldr (· * ·) 1

def maxStep95 (x : Nat) : Nat :=
  if x < 64 then min (x^5) (7573500*(x+1)) else 7573500*(x+1)

def rowStep95 (x u v w : Nat) : Bool :=
  let m := (u.lcm v).lcm w
  m != 0 && (List.range' 1 (maxStep95 x / m)).all fun n =>
    let y := x + m*n
    x^5%y != 0 || (x+1)^5%(y+1) != 0 || (x+2)^5%(y+2) != 0

def scanStep95 : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k+1, x, u, v =>
    let w := radStep95 (x+2)
    rowStep95 x u v w && scanStep95 k (x+1) v w

def allStep95 : Bool := scanStep95 7573499 1 (radStep95 1) (radStep95 2)

end Stage95
