import FullCoverage50
open Stage50
def main : IO Unit := do
 for (t,c) in [(11,r11.zip (bits f11)),(13,r13.zip (bits f13))] do
  let out := String.intercalate "\n" (c.map fun (q,b) => s!"{t},{u q},{m q},{A q},{z q},{if b then 1 else 0}")
  IO.FS.writeFile s!"round{t}_labels54.csv" ("k,u,M,A,z,survives\n"++out++"\n")
