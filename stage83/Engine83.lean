import Std
namespace Stage83

/-- A fixed number of binary steps suffices for all the small tables.
    The terminal branch is valid for an arbitrary remaining exponent. -/
def powTab83 (l : Nat) : Nat → Nat → Nat → Nat
  | 0, x, n => x^n%l
  | k+1, x, n =>
    let z := powTab83 l k (x*x%l) (n/2)
    if n%2=0 then z else (z*x)%l

def table83 (l x : Nat) : Array Nat :=
  Array.ofFn (fun j : Fin (l-1) => powTab83 l 20 x j.val)

def width83 (l : Nat) := (l-1) / Nat.gcd (l-1) 6

structure Field83 where
  l : Nat
  base3 : Array Nat
  base2 : Array Nat
  G : Array Nat
  X : Array Nat
  sixth : Array Nat

@[inline] def at83 (a : Array Nat) (i : Nat) := a[i]?.getD 0

def make83 (A l g : Nat) : Field83 :=
  let G := Array.ofFn (fun j : Fin (width83 l) => powTab83 l 20 (g^6%l) j.val)
  let X := Array.ofFn (fun j : Fin (width83 l) => (1+2^A * at83 G j.val)^3%l)
  let sixth := Array.ofFn (fun j : Fin l => j.val^6%l)
  ⟨l, table83 l 3, table83 l (2^6), G, X, sixth⟩

/-- Check the nonzero sixth powers downwards. In particular X=0 is allowed. -/
def scan83 (F : Field83) (a b D : Nat) : Nat → Bool
  | 0 => false
  | i+1 =>
    let z := (a * at83 F.X i + F.l - 1) % F.l
    let y := at83 F.G ((D*i)%F.G.size)
    if at83 F.sixth z == b*y%F.l then true else scan83 F a b D i

/-- a=1 covers the exceptional choice y=0. -/
def pass83 (F : Field83) (D R U : Nat) : Bool :=
  let a := at83 F.base3 (U%(F.l-1))
  let b := at83 F.base2 (R%(F.l-1))
  a == 1 || scan83 F a b D F.G.size

end Stage83
