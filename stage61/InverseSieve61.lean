import InverseFilter61
import Sieve51
namespace Stage61
open Stage51 Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def walkInv61 (c : Case) : Prepared → Nat → Nat → Nat → Bool
  | [],_,_,_ => true
  | (k,ts)::rest,m,j,e =>
    let n := m*k
    anyBelow (fun i =>
      let J := j+i*m
      if J.gcd (n.gcd c.A) != 1 || J.gcd (n.gcd c.S) != 1 then false
      else anyBelow (fun z =>
        let E := e+z*m
        invGood61 c.A c.S c.u n J E &&
        ts.all (fun t => localOK t c.u J E) &&
        walkInv61 c rest n J E) k) k

def excludedInv61 (fs : Fields) (c : Case) : Bool :=
  validCase c && !(walkInv61 c (prepare c fs) 1 0 0)

def plan2520 : Specs := [(2,[]),(2,[(5,2)]),(2,[]),(3,[(7,3),(13,2)]),(3,[(19,2),(37,2),(73,5)]),(5,[(11,2),(31,3),(41,6),(61,2),(181,2)]),(7,[(29,2),(43,3),(71,7),(127,3),(211,2),(281,3),(421,2),(631,3),(2521,17)])]
def excludedRows61 : List Case := [
  ⟨3,6,385,1⟩,
  ⟨159,6,217,1⟩,
  ⟨299,6,413,5⟩,
  ⟨407,6,301,1⟩,
  ⟨443,6,335,5⟩,
  ⟨627,6,355,1⟩,
  ⟨731,6,35,5⟩,
  ⟨903,6,115,1⟩,
  ⟨943,6,217,1⟩,
  ⟨1059,6,7,1⟩,
  ⟨1083,6,133,1⟩,
  ⟨1083,6,385,1⟩,
  ⟨1139,6,133,1⟩,
  ⟨1419,18,91,1⟩,
  ⟨1443,6,385,1⟩,
  ⟨1527,6,385,1⟩,
  ⟨1563,6,385,1⟩,
  ⟨1587,6,301,1⟩,
  ⟨1755,18,7,13⟩,
  ⟨1755,18,91,1⟩,
  ⟨1767,6,385,1⟩,
  ⟨1899,18,35,17⟩,
  ⟨2171,6,35,5⟩,
  ⟨2203,6,217,1⟩]
theorem allDirectExclusions61 : excludedRows61.length=24 ∧ excludedRows61.all (excludedInv61 (makeFields plan2520))=true := by native_decide

def labelCount61 (m : Nat) : Nat := ((List.range (m+1)).filter (fun a =>
  a>0 && a%6==0 && m%a==0)).foldl (fun acc a =>
  acc+((List.range (m/a)).filter (fun z => z.gcd (a.gcd (m/a))==1)).length) 0
theorem labelCounts61 : labelCount61 840=192 ∧ labelCount61 2520=576 := by native_decide
#print axioms Stage61.allDirectExclusions61
#print axioms Stage61.labelCounts61
end Stage61
