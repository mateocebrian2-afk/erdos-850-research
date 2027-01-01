import Engine83
import Index83
namespace Stage84
open Stage83

def index84 (l : Nat) (G : Array Nat) : Array Nat := Id.run do
  let mut idx := Array.replicate l 0
  for j in [:G.size] do
    idx := idx.setIfInBounds (at83 G j) j
  return Array.ofFn (fun y : Fin l => at83 idx (y.val^6%l))

def verified84 (l : Nat) (G I : Array Nat) : Bool :=
  (List.range l).all fun y =>
    let j := at83 I y
    y == 0 || (decide (j < G.size) && at83 G j == y^6%l)

structure Field84 where
  F : Field83
  I : Array Nat
  W : Array Nat

def make84 (A D l g : Nat) : Field84 :=
  let F := make83 A l g
  let I := index84 l F.G
  let W := Array.ofFn (fun i : Fin F.G.size => at83 F.G ((D*i.val)%F.G.size))
  ⟨F,I,W⟩

def scan84 (E : Field84) (a b B : Nat) : Nat → Bool
  | 0 => false
  | i+1 =>
    let x := at83 E.F.X i
    let z := (a*x + E.F.l - 1) % E.F.l
    let w := at83 E.F.G ((B * at83 E.I z)%E.F.G.size)
    if x != 0 && z != 0 && w == (b*at83 E.W i)%E.F.l then true
    else scan84 E a b B i

def pass84 (E : Field84) (B R U : Nat) : Bool :=
  let a := at83 E.F.base3 (U%(E.F.l-1))
  let b := at83 E.F.base2 (R%(E.F.l-1))
  scan84 E a b B E.F.G.size

end Stage84
