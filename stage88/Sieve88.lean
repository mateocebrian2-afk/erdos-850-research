import Engine88
namespace Stage88
open Stage84

/-- At modulus N, store R modulo N/6 and T modulo N. -/
abbrev Row88 := Nat × Nat

def shiftTest88 (A d u N T : Nat) : Bool :=
  let v := Nat.gcd N 256
  let w := Nat.gcd N 64
  T%8 == 0 && T%3 != 0 &&
    (d%3 != 0 || (decide (77 ≤ u) && (T+u)%N == 1%N)) &&
    (A != 1 || T%v == 0 || T%v == (96*u)%v) &&
    (A != 5 || T%w == 0 || T%w == (24*u)%w)

def lift88 (A B d u M f : Nat) (fs : List Field84) (x : Row88) : List Row88 :=
  (List.range f).flatMap fun k =>
    let T := x.2+M*k
    if shiftTest88 A d u (M*f) T then
      ((List.range f).map fun j => (x.1+M/6*j,T)).filter fun z =>
        fs.all fun E => pass84 E B z.1 z.2
    else []

def step88 (A B d u M f : Nat) (bank : List Field84) (rows : List Row88) :
    List Row88 :=
  if rows.isEmpty then [] else
    let fs := bank.map (tune88 A d u)
    rows.flatMap (lift88 A B d u M f fs)

def seed88 : List Row88 := (List.range 6).map fun k => (0,k)

def rows88 (A B d u : Nat) : List Row88 :=
  let s := step88 A B d u 6 4 (bank88 24) seed88
  let s := step88 A B d u 24 2 (bank88 48) s
  let s := step88 A B d u 48 5 (bank88 240) s
  let s := step88 A B d u 240 3 (bank88 720) s
  let s := step88 A B d u 720 7 (bank88 5040) s
  let s := step88 A B d u 5040 3 (bank88 15120) s
  let s := step88 A B d u 15120 11 (bank88 166320) s
  let s := step88 A B d u 166320 2 (bank88 332640) s
  let s := step88 A B d u 332640 2 (bank88 665280) s
  let s := step88 A B d u 665280 2 (bank88 1330560) s
  step88 A B d u 1330560 2 (bank88 2661120) s

def lateTest88 (u : Nat) (x : Row88) : Bool :=
  decide (23 ≤ u) && decide (21000 ≤ (x.2+u)%2661120)

def test88 (A B d u : Nat) : Bool :=
  d%2 == 0 || Nat.gcd B d != 1 || (rows88 A B d u).all (lateTest88 u)

def chart88 (A B u : Nat) : Bool :=
  (List.range (6*B)).all fun d => test88 A B d u

/-- The same enumeration as Stage87.pairs87, grouped by the outer exponent. -/
def batch88 (A i : Nat) : Bool :=
  (List.range (104/(2*i+3))).all fun j => chart88 A (j+1) (3*(2*i+3))

def block88 (A r : Nat) : Bool :=
  (List.range 51).all fun i => i%4 != r || batch88 A i

end Stage88
