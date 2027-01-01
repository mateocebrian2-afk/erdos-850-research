import Engine83

namespace Stage90
open Stage83

def wheel90 (p : Nat) : Bool :=
  if Nat.gcd p (3*5*7*11*13*17*19*23*29*31*37*41*43) != 1 then true
  else powTab83 (p^2) 25 3 (p-1) != 1 || powTab83 (p^3) 25 3 (p-1) != 1

def screen90 (k : Nat) : Bool :=
  (List.range k).all fun i => (List.range 1000).all fun j => wheel90 (2*(1000*i+j)+40001)

end Stage90
