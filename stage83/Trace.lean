import Sieve83
open Stage83

/-- Diagnostic only. Neither this program nor its output is used by Close83. -/
def main : IO Unit := do
  IO.println "A,M,rows"
  for a in [1,5] do
    let mut s := seed83
    for (m,f) in [(6,6),(36,5),(180,2),(360,7),(2520,2),(5040,3),
                  (15120,11),(166320,2),(332640,2)] do
      s := step83 a m f s
      IO.println s!"{a},{m*f},{s.length}"
      (← IO.getStdout).flush
