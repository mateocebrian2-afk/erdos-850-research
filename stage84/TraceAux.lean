import AuxData84
import Primes84
open Stage84

def main : IO Unit := do
  for p in primes84 do
    let a := aux12 p
    let b := auxStep84 p 12 2 2 2 a
    let c := auxStep84 p 24 4 3 3 b
    let d := auxStep84 p 72 12 5 5 c
    IO.println s!"{p},{a.length},{b.length},{c.length},{d.length}"
