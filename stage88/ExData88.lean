import Std

namespace Stage88


/-- Raw exponents when testing whether p could be a field characteristic. -/
structure ExRow88 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  t : Nat
  u : Nat

def exFields88 (M : Nat) : List Nat :=
  match M with
  | 12 => [5,7,13]
  | 36 => [19,37]
  | 72 => [73]
  | 360 => [11,31,41,61,181]
  | _ => []

/-- Clearing 3^u makes this comparison valid for both orders of t and u.
    Add the period to exponents on bases that could vanish. -/
def exTest88 (p M l : Nat) (x : ExRow88) : Bool :=
  let y := ((2^x.a%l)*((p%l)^(x.b+M)%l)+1)%l
  let z := ((2^x.c%l)*((p%l)^(x.d+M)%l)+1)%l
  ((3^x.t%l)*(y^(x.u+M)%l))%l == ((3^x.u%l)*z)%l

def exLift88 (x M f : Nat) : List Nat :=
  (List.range f).map fun i => x+M*i

def exExpand88 (M f : Nat) (x : ExRow88) : List ExRow88 :=
  ((exLift88 x.b M f).filter fun b => b%6==0).flatMap fun b =>
    ((exLift88 x.u M f).filter fun u => u%6==3 && (if b=0 then M*f else b)*u<1890).flatMap fun u =>
    ((exLift88 x.a M f).filter fun a => a%2==1 && a%3!=0).flatMap fun a =>
    ((exLift88 x.t M f).filter fun t =>
      t%3!=0 && t%(Nat.gcd (M*f) 8)==u%(Nat.gcd (M*f) 8)).flatMap fun t =>
    ((exLift88 x.d M f).filter fun d => d%2==1).flatMap fun d =>
    (exLift88 x.c M f).map fun c => ⟨a,b,c,d,t,u⟩

def exStep88 (p M f : Nat) (xs : List ExRow88) : List ExRow88 :=
  xs.flatMap fun x => (exExpand88 M f x).filter fun y =>
    (exFields88 (M*f)).all fun l => exTest88 p (M*f) l y

def ex12 (p : Nat) := exStep88 p 1 12 [⟨0,0,0,0,0,0⟩]
def ex36 (p : Nat) := exStep88 p 12 3 (ex12 p)
def ex72 (p : Nat) := exStep88 p 36 2 (ex36 p)
def ex360 (p : Nat) := exStep88 p 72 5 (ex72 p)

/-- Field characteristics up to 500000 for all levels dividing 5322240. -/
def primesEx88 : List Nat :=
  [5,7,11,13,17,19,23,29,31,37,41,43,61,67,71,
    73,89,97,109,113,127,181,193,199,211,241,257,271,281,331,
    337,353,379,397,421,433,449,463,541,577,617,631,641,661,673,
    757,769,881,991,1009,1153,1321,1409,2017,2113,2161,2311,2377,2521,2689,
    2971,3169,3361,3457,3697,4159,4481,4621,5281,6337,7393,7561,7681,8317,8641,
    9241,9857,10753,12097,13441,14081,15121,16633,17921,18481,19009,20161,21121,23041,23761,
    26881,29569,30241,32257,47521,55441,63361,66529,84481,96769,98561,110881,118273,161281,177409,
    241921,332641]

def exCheck88 : Bool := primesEx88.all fun p => (ex360 p).isEmpty

end Stage88
