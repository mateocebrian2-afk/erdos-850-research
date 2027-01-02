import Mathlib.Data.Nat.Basic

namespace Stage110

def rowsOdd110 : List (ℕ × List ℕ) :=
  [(4,[5]),(3,[9,7,13]),(5,[25,11,31,61]),(3,[19,37,181]),(2,[41,73])]

def goodOdd110 (q k b p : ℕ) : Bool :=
  if p == 5 then (q == 2 || q == 3) && (k == 1 || k == 4) && (b == 2 || b == 3)
  else if p == 9 || p == 25 then (2*b+k)%p == 0
  else (q != 0 || p%8 == 1 || p%8 == 7) &&
    (List.range p).any fun z =>
      (2*b+k)%p == ((k+2)*(z*z))%p &&
      ((z*b)*(z*b)%p != 1 || z*z%p == 1) &&
      (z*z%p != 1 || (k+3)%p == 0)

def testOdd110 (u a b p : ℕ) : Bool :=
  let q := (3*2^u+1)%p
  goodOdd110 q (q^(a+1)%p) (q^(b+1)%p) p

def treeOdd110 : List (ℕ × List ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _ => true
  | (k,ps)::s, m, u, a, b =>
    (List.range k).any fun i => (List.range k).any fun j => (List.range k).any fun l =>
      let v := u+m*i
      let c := a+m*j
      let d := b+m*l
      ps.all (testOdd110 v c d) && treeOdd110 s (m*k) v c d

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
theorem emptyOdd110 : treeOdd110 rowsOdd110 1 0 0 0 = false := by decide +kernel

end Stage110
