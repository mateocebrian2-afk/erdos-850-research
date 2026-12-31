import Std

namespace Stage45
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def mpow (l x n : Nat) : Nat :=
  if n=0 then 1%l else
    let r := mpow l x (n/2)
    if n%2=0 then (r*r)%l else ((r*r)%l*(x%l))%l
termination_by n
decreasing_by omega


structure Table where
  l : Nat
  R : Nat
  S : Nat
  u : Nat
  Y : Array Nat
  X : Array Nat
  W : Array Nat

def table (R S u l : Nat) : Table :=
  ⟨l,R,S,u,
   (Array.range l).map (fun y => mpow l y (R%(l-1))),
   (Array.range l).map (fun x => mpow l x (S%(l-1))),
   (Array.range l).map (fun x => mpow l (x+1) u)⟩

def localOK (T : Table) (j e : Nat) : Bool :=
  let l := T.l
  let v := mpow l 3 (e%(l-1))
  let w := mpow l 2 (j%(l-1))
  (List.range (l-2)).any fun i =>
    let x := i+1
    let y := (v*T.W[x]!+(l-1))%l
    y != 0 && T.Y[y]! == (w*T.X[x]!)%l


def Plan := List (Nat × List Nat)
def plan : Plan :=
  [(8,[5]),(2,[17]),(3,[7,13]),(7,[29,43,113,337]),
    (3,[19,37,73,127,1009]),
    (5,[11,31,41,61,71,181,211,241,281,421,631,2521]),
    (3,[109,271,379,433,541,757,2161,7561,15121]),
    (2,[97,673,2017,3361,30241]),(2,[193,449,577,8641,12097,20161]),
    (11,[23,67,89,199,331,353,397,463,617,661,881,991,1321,2113,2311,
      2377,2971,3169,3697,4159,4621,5281,6337,7393,8317,9241,16633,18481,19009,23761])]

def good (R S u m j e : Nat) : Bool :=
  j.gcd (m.gcd R) == 1 && j.gcd (m.gcd S) == 1 &&
  e%(m.gcd 8) == 0 && e.gcd (m.gcd u) == 1

abbrev Prepared := List (Nat × List Table)
def prepare (R S u : Nat) (ps : Plan) : Prepared :=
  ps.map fun (k,ls) => (k,ls.map (table R S u))

def walk (R S u : Nat) : Prepared → Nat → Nat → Nat → Bool
  | [],_,_,_ => true
  | (k,ls)::rest,m,j,e =>
    let n := m*k
    (List.range k).any fun i =>
      (List.range k).any fun z =>
        let j' := j+i*m
        let e' := e+z*m
        good R S u n j' e' &&
        ls.all (fun l => localOK l j' e') &&
        walk R S u rest n j' e'

def sieve (R S u : Nat) (ps : Plan) : Bool :=
  walk R S u (prepare R S u ps) 1 0 0


def plan78 : Plan := plan ++ [(1,[47521,55441,66529])]
def plan13 : Plan := plan78 ++ [(13,[53,79,131,157,313,521,547,859,911,937,1093,1171,1249,1873,2003,2081,2341,2731,2861,3121,3433,3511,6007,6553,7489,7723,8009,8191,8581,8737,9829,13729,14561,16381,20021,20593,21841,24571,25741,26209,27457,28081,36037,37441,38611,39313,48049,51481,65521,72073,96097])]

theorem small_5_0 : sieve 1890 23 5 plan = false := by native_decide
theorem small_5_1 : sieve 1890 407 5 plan = false := by native_decide
theorem small_5_2 : sieve 1890 439 5 plan = false := by native_decide
theorem small_5_3 : sieve 1890 823 5 plan = false := by native_decide
theorem small_5_4 : sieve 1890 151 5 plan = false := by native_decide
theorem small_5_5 : sieve 1890 887 5 plan = false := by native_decide
theorem small_5_6 : sieve 1890 919 5 plan = false := by native_decide
theorem small_5_7 : sieve 1890 247 5 plan = false := by native_decide
theorem small_5_8 : sieve 1890 631 5 plan = false := by native_decide
theorem small_5_9 : sieve 1890 311 5 plan = false := by native_decide
theorem small_5_10 : sieve 1890 1399 5 plan = false := by native_decide
theorem small_5_11 : sieve 20790 29 5 plan = false := by native_decide
theorem small_7_0 : sieve 1890 19 7 plan = false := by native_decide
theorem small_7_1 : sieve 1890 403 7 plan = false := by native_decide
theorem small_7_2 : sieve 1890 83 7 plan = false := by native_decide
theorem small_7_3 : sieve 1890 467 7 plan = false := by native_decide
theorem small_7_4 : sieve 1890 499 7 plan = false := by native_decide
theorem small_7_5 : sieve 1890 179 7 plan = false := by native_decide
theorem small_7_6 : sieve 1890 211 7 plan = false := by native_decide
theorem small_7_7 : sieve 1890 947 7 plan = false := by native_decide
theorem small_7_8 : sieve 1890 979 7 plan = false := by native_decide
theorem small_7_9 : sieve 1890 307 7 plan = false := by native_decide
theorem small_7_10 : sieve 1890 691 7 plan = false := by native_decide
theorem small_7_11 : sieve 20790 17 7 plan = false := by native_decide
end Stage45
