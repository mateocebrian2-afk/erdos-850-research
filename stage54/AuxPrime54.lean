import PrimeCheck49
import Sieve51
namespace Stage54
open Stage51 Stage49
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def auxPairs54 : List (Nat × Nat) := [(5,2),(7,3),(11,2),(13,2),(17,3),(19,2),(23,5),(29,2),(31,3),(37,2),(41,6),(43,3),(53,2),(61,2),(67,2),(71,7),(73,5),(79,3),(89,3),(97,5),(109,6),(113,3),(127,3),(131,2),(157,5),(181,2),(193,5),(199,3),(211,2),(241,7),(271,6),(281,3),(313,10),(331,3),(337,10),(353,3),(379,2),(397,5),(421,2),(433,5),(449,3),(463,3),(521,3),(541,2),(547,2),(577,5),(617,3),(631,3),(661,2),(673,5),(757,2),(859,2),(881,3),(911,17),(937,5),(991,6),(1009,11),(1093,5),(1171,2),(1249,7),(1321,13),(1873,10),(2003,5),(2017,5),(2081,3),(2113,5),(2161,23),(2311,3),(2341,7),(2377,5),(2521,17),(2731,3),(2861,2),(2971,10),(3121,7),(3169,7),(3361,22),(3433,5),(3511,7),(3697,5),(4159,3),(4621,2),(5281,7),(6007,3),(6337,10),(6553,10),(7393,5),(7489,7),(7561,13),(7723,3),(8009,3),(8191,17),(8317,6),(8581,6),(8641,17),(8737,5),(9241,13),(9829,10),(12097,5),(13729,23),(14561,6),(15121,11),(16381,2),(16633,15),(18481,13),(19009,23),(20021,3),(20161,13),(20593,5),(21841,11),(23761,7),(24571,7),(25741,6),(26209,11),(27457,7),(28081,19),(30241,11),(36037,2),(37441,17),(38611,3),(39313,10),(47521,17),(48049,17),(51481,17),(55441,38),(65521,17),(66529,19),(72073,5),(96097,5),(108109,2),(110881,69),(120121,29),(123553,5),(131041,17),(180181,6),(192193,5),(196561,11),(216217,15),(270271,7),(332641,19),(393121,23),(411841,7),(432433,5),(540541,14),(576577,10),(617761,19),(786241,53),(960961,23),(4324321,17)]
def primeRegistry54 : List Stage49.PData := Stage49.batch0++Stage49.batch1++Stage49.batch2++Stage49.batch3++Stage49.batch4++Stage49.batch5++Stage49.batch6++Stage49.batch7++Stage49.batch8
theorem allRegistryChecked54 : primeRegistry54.all Stage49.check=true := by
  simp only [primeRegistry54,List.all_append,Stage49.primeBatch0,Stage49.primeBatch1,Stage49.primeBatch2,Stage49.primeBatch3,Stage49.primeBatch4,Stage49.primeBatch5,Stage49.primeBatch6,Stage49.primeBatch7,Stage49.primeBatch8,Bool.and_self]
theorem auxPrimeCount54 : auxPairs54.length=149 := by native_decide
theorem auxRegistry54 : auxPairs54.all (fun p => (primeRegistry54.map (fun d => (d.l,d.g))).contains p)=true := by native_decide
theorem auxFields54 : (auxPairs54.filter (fun p => p.1≤100000)).all (fun (l,g) => fieldOK (makeField l g))=true := by native_decide
end Stage54
#print axioms Stage54.allRegistryChecked54
#print axioms Stage54.auxPrimeCount54
#print axioms Stage54.auxRegistry54
#print axioms Stage54.auxFields54
