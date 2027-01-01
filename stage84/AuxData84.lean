import Std
namespace Stage84

/-- Raw exponents for a fixed base p. Only m is reduced modulo M/6. -/
structure AuxRow84 where
  a : Nat
  m : Nat
  c : Nat
  d : Nat
  u : Nat

def auxFields84 (M : Nat) : List Nat :=
  match M with
  | 12 => [5,7,13]
  | 72 => [19,37,73]
  | 360 => [11,31,41,61,181]
  | _ => []

/-- The extra M in both exponents of p makes both powers vanish
    at l=p, including when a reduced exponent is zero. -/
def auxTest84 (p M l : Nat) (x : AuxRow84) : Bool :=
  let y := ((2^x.a%l)*(p^(6*x.m+M)%l)+1)%l
  y != 0 && ((3^x.u%l)*y^3)%l == ((2^x.c%l)*(p^(x.d+M)%l)+1)%l

def auxAccept84 (p M : Nat) (x : AuxRow84) : Bool :=
  x.a%2 == 1 && x.a%3 != 0 && x.d%2 == 1 && x.d%3 != 0 &&
  x.u%2 == 0 && x.u%3 != 0 && (M%8 != 0 || x.u%8 != 6) &&
  (auxFields84 M).all (fun l => auxTest84 p M l x)

def auxExpand84 (M N f g : Nat) (x : AuxRow84) : List AuxRow84 :=
  (List.range f).flatMap fun i =>
    (List.range g).flatMap fun j =>
      (List.range f).flatMap fun k =>
        (List.range f).flatMap fun v =>
          (List.range f).map fun w =>
            ⟨x.a+M*i, x.m+N*j, x.c+M*w, x.d+M*v, x.u+M*k⟩

def auxStep84 (p M N f g : Nat) (xs : List AuxRow84) : List AuxRow84 :=
  xs.flatMap fun x => (auxExpand84 M N f g x).filter (auxAccept84 p (M*f))

def aux12 (p : Nat) : List AuxRow84 :=
  auxStep84 p 1 1 12 2 [⟨0,0,0,0,0⟩]
def aux24 (p : Nat) : List AuxRow84 :=
  auxStep84 p 12 2 2 2 (aux12 p)
def aux72 (p : Nat) : List AuxRow84 :=
  auxStep84 p 24 4 3 3 (aux24 p)
def aux360 (p : Nat) : List AuxRow84 :=
  auxStep84 p 72 12 5 5 (aux72 p)
def auxOK84 (p : Nat) : Bool := (aux360 p).isEmpty

end Stage84
