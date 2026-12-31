import Std
namespace Stage61
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def chartLabels61 (m : Nat) : List (Nat × Nat) :=
  ((List.range (m+1)).filter (fun a => a>0 && a%6==0 && m%a==0)).flatMap (fun a =>
    ((List.range (m/a)).filter (fun z => z.gcd (a.gcd (m/a))==1)).map (fun z => (a,z)))

def coprimeRejectCount61 (m : Nat) : Nat :=
  let labels := chartLabels61 m
  ((List.range m).filter (fun u => u%2==1)).foldl (fun acc u =>
    acc+labels.countP (fun (a,z) => z.gcd (u.gcd (m/a)) != 1)) 0

theorem inverseUniformCounts61 :
    (chartLabels61 840).length=192 ∧
    (chartLabels61 2520).length=576 ∧
    coprimeRejectCount61 840=4080 ∧ coprimeRejectCount61 2520=36720 := by native_decide
#print axioms Stage61.inverseUniformCounts61
end Stage61
