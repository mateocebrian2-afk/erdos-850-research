import AuxPrime54
import Combined11_54
import Combined13_54
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def specRegistry54 (s : Specs) : Bool := s.all (fun (_,ls) => ls.all (fun p => auxPairs54.contains p))
theorem direct11Registry54 : specRegistry54 roundPlan=true ∧
  roundPlan.foldl (fun n (k,_) => n*k) 1=665280 := by native_decide
theorem direct13Registry54 : direct13Bundles.all (fun b => specRegistry54 b.spec)=true := by native_decide
theorem alt11Registry54 : reducedBundles11.all (fun b => specRegistry54 b.spec)=true := by native_decide
theorem reduced13Registry54 : reducedBundles13.all (fun b => specRegistry54 b.spec)=true := by native_decide
end Stage54
#print axioms Stage54.direct11Registry54
#print axioms Stage54.direct13Registry54
#print axioms Stage54.alt11Registry54
#print axioms Stage54.reduced13Registry54
