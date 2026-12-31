import Std
namespace Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def mpow (l x n : Nat) : Nat :=
  if n=0 then 1%l else
    let r := mpow l x (n/2)
    if n%2=0 then (r*r)%l else ((r*r)%l*(x%l))%l
termination_by n
decreasing_by omega

structure Field where
  l : Nat
  root : Nat
  ex : Array Nat
  lg : Array Nat
  plus : Array Nat
  minus : Array Nat

def makeField (l g : Nat) : Field := Id.run do
  let L := l-1
  let mut ex := Array.emptyWithCapacity L
  let mut lg := Array.replicate l l
  let mut x := 1
  for i in [0:L] do
    ex := ex.push x
    lg := lg.setIfInBounds x i
    x := x*g%l
  let plus := ex.map fun x => lg[(x+1)%l]?.getD l
  let minus := ex.map fun x => lg[x-1]?.getD l
  return ⟨l,g,ex,lg,plus,minus⟩

/-- Finite validation of the cyclic table, including an inverse at each
    nonzero residue and recurrence from the specified generator. -/
def fieldOK (F : Field) : Bool :=
  let l := F.l
  let L := l-1
  F.ex.size==L && F.lg.size==l && F.plus.size==L && F.minus.size==L &&
  F.ex[0]?.getD 0==1 && F.lg[0]?.getD 0==l &&
  (List.range L).all (fun i =>
    let x := F.ex[i]?.getD 0
    x>0 && x<l && F.lg[x]?.getD l==i &&
    F.ex[(i+1)%L]?.getD 0==x*F.root%l &&
    F.plus[i]?.getD 0==F.lg[(x+1)%l]?.getD l &&
    F.minus[i]?.getD 0==F.lg[x-1]?.getD l) &&
  (List.range L).all (fun i =>
    let x := i+1
    let j := F.lg[x]?.getD l
    j<L && F.ex[j]?.getD 0==x)

abbrev Specs := List (Nat × List (Nat × Nat))
abbrev Fields := List (Nat × List Field)
def makeFields (ps : Specs) : Fields :=
  ps.map fun (k,ls) => (k,ls.map fun (l,g) => makeField l g)

structure Case where
  u : Nat
  A : Nat
  S : Nat
  invA : Nat
  deriving Repr

structure Item where
  F : Field
  L : Nat
  G : Nat
  N : Nat
  inv : Nat
  R : Nat
  S : Nat
  l2 : Nat
  l3 : Nat

def item (c : Case) (F : Field) : Item :=
  let L := F.l-1
  let G := Nat.gcd c.A L
  ⟨F,L,G,L/G,c.invA%G,c.A%L,c.S%L,F.lg[2]?.getD F.l,F.lg[3]?.getD F.l⟩

@[inline] def hit (T : Item) (u w v i : Nat) : Bool :=
  let a := T.F.plus[i]?.getD T.F.l
  if a==T.F.l then false
  else
    let b := T.F.minus[(v+u*a)%T.L]?.getD T.F.l
    b  !=  T.F.l && (T.R*b)%T.L == (w+T.S*i)%T.L

/-- The orbit is traversed by its index, not by testing a guessed a. -/
def seek (T : Item) (u w v i : Nat) : Nat → Bool
  | 0 => false
  | n+1 => hit T u w v (i+n*T.G) || seek T u w v i n

@[inline] def localOK (T : Item) (u j e : Nat) : Bool :=
  let w := ((j%T.L)*T.l2)%T.L
  let v := ((e%T.L)*T.l3)%T.L
  let i := (T.G-((w%T.G)*T.inv)%T.G)%T.G
  seek T u w v i T.N

abbrev Prepared := List (Nat × List Item)
def prepare (c : Case) (fs : Fields) : Prepared :=
  fs.map fun (k,ls) => (k,ls.map (item c))

@[specialize] def anyBelow (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => f n || anyBelow f n

@[inline] def bitDigit (c : Case) (n j e a v : Nat) : Bool :=
  e%v==0 && e%(2*v) != 0 &&
  (j+c.S*a)%(n.gcd c.A)==0 &&
  (5*e+c.u*v)%((n.gcd 4096).gcd (8*v))==0

@[inline] def good (c : Case) (n j e Ereq : Nat) : Bool :=
  j.gcd (n.gcd c.A)==1 && j.gcd (n.gcd c.S)==1 &&
  e%(n.gcd Ereq)==0 && e.gcd (n.gcd c.u)==1 &&
  (Ereq != 8 || e%(n.gcd 4096)==0 ||
    bitDigit c n j e 5 8 || bitDigit c n j e 7 32 ||
    bitDigit c n j e 11 512 || bitDigit c n j e 13 2048)

@[inline] def qOK (c : Case) (n j e l : Nat) : Bool :=
  n%l != 0 || n%(l-1) != 0 || j%l != 0 ||
  (let y := (mpow l 3 ((e+c.u)%(l-1))+l-1)%l
   y != 0 && mpow l y (c.A%(l-1)) == mpow l 2 ((j+c.S)%(l-1)))

def qAll (c : Case) (n j e : Nat) : Bool :=
  [5,7,11,13,17,19,23,29].all (qOK c n j e)

def walk (c : Case) (Ereq : Nat) : Prepared → Nat → Nat → Nat → Bool
  | [],_,_,_ => true
  | (k,ts)::rest,m,j,e =>
    let n := m*k
    anyBelow (fun i =>
      let J := j+i*m
      if J.gcd (n.gcd c.A) != 1 || J.gcd (n.gcd c.S) != 1 then false
      else anyBelow (fun z =>
        let E := e+z*m
        good c n J E Ereq && qAll c n J E &&
        ts.all (fun t => localOK t c.u J E) &&
        walk c Ereq rest n J E) k) k

def validCase (c : Case) : Bool :=
  c.A>0 && c.S.gcd c.A==1 && (c.invA*c.S)%c.A==1%c.A

def excluded (fs : Fields) (Ereq : Nat) (c : Case) : Bool :=
  validCase c && !(walk c Ereq (prepare c fs) 1 0 0)

end Stage51
