import FieldData84

namespace Stage84

/-- All auxiliary primes used by the projective sieve. -/
def primes84 : List Nat :=
  ([36,180,360,2520,5040,15120,166320,332640,665280,1330560].flatMap data84).map Prod.fst

end Stage84
