import Std
namespace Stage60
structure Child where
  A : Nat
  z : Nat
  S : Nat
  lam : Nat
  status : Nat
  deriving Repr
structure Parent where
  u : Nat
  A : Nat
  z : Nat
  S : Nat
  complete : Bool
  rows : List Child
  deriving Repr
def childAudit60 (p : Parent) (i : Nat) (c : Child) : Bool :=
  let r := 665280/p.A
  let A := if i=13 then 13*p.A else p.A
  let z := if i=13 then 13*p.z%r else p.z+i*r
  c.A==A && c.z==z && c.S.gcd c.A==1 && c.S%(8648640/c.A)==c.z &&
  c.lam.gcd 665280==1 && (c.lam*p.A)%665280==c.A%665280 &&
  (c.lam*p.S)%665280==c.S%665280 && c.status<3 &&
  (c.status != 0 || p.complete)
def parentAudit60 (p : Parent) : Bool :=
  (p.u==3 || p.u==9) && p.A>0 && 665280%p.A==0 &&
  p.z<665280/p.A && p.S.gcd p.A==1 && p.S%(665280/p.A)==p.z &&
  p.rows.length==14 &&
  (List.zip (List.range 14) p.rows).all (fun (i,c) => childAudit60 p i c)
end Stage60
