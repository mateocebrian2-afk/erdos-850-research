import Grid92
namespace Stage92

def quickExp (p : Nat) :=
  if p=2 then 30 else if p=3 then 19 else if p=5 then 13 else
  if p=7 then 11 else if p≤13 then 8 else 7

def maxK (b : Nat) := (7573500/b+1)^3

def testPower (p q Q b : Nat) : Bool :=
  b == 1 || b%p == 0 ||
  (let A := b^20
   let K := maxK b
   valid92 A q (shortCandidate A q) K ||
   valid92 A Q (longCandidate A Q) K)

def testRow (p : Nat) : Bool :=
  let q := p^(quickExp p)
  let Q := p^100
  (List.range 5049).all (fun i =>
    (List.range' (1500*i+1) 1500).all (testPower p q Q))

def smallList := [2,3,5,7,11,13,17,19,23]
def reachTable : Bool := smallList.all testRow

end Stage92
