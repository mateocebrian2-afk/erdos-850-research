import Alt11Data56_00
import Alt11Data56_01
import Alt11Data56_02
import Alt11Data56_03
import Alt11Data56_04
import Alt11Data56_05
import Alt11Data56_06
import Alt11Data56_07
import Alt11Data56_08
import Reduced13Data56_00
import Reduced13Data56_01
import Reduced13Data56_02
import Reduced13Data56_03
import Reduced13Data56_04
import Reduced13Data56_05
import Reduced13Data56_06
import Reduced13Data56_07
import Reduced13Data56_08
import Reduced13Data56_09
import Reduced13Data56_10
import Reduced13Data56_11
import Direct13Data56_00
import Direct13Data56_01
namespace Stage56
open Stage51 Stage52 Stage54 Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def Alt11Bundles56 : List ReducedBundle54 := Alt11Data56_00++Alt11Data56_01++Alt11Data56_02++Alt11Data56_03++Alt11Data56_04++Alt11Data56_05++Alt11Data56_06++Alt11Data56_07++Alt11Data56_08
theorem Alt11Audit56 : Alt11Bundles56.all reducedAudit56=true := by
  simp only [Alt11Bundles56,List.all_append,Alt11Data56_00Audit,Alt11Data56_01Audit,Alt11Data56_02Audit,Alt11Data56_03Audit,Alt11Data56_04Audit,Alt11Data56_05Audit,Alt11Data56_06Audit,Alt11Data56_07Audit,Alt11Data56_08Audit,Bool.and_self]
theorem Alt11Compatibility56 (s : Input55) (b : ReducedBundle54) (hb : b∈Alt11Bundles56)
    (c : Case) (hc : c∈b.cases) (h : Normalized54 s.B s.D s.u (reducedChart54 b c)) : ReducedCompatible54 b.spec c :=
  reducedCompatible56 s b c hc (List.all_eq_true.mp Alt11Audit56 b hb) h
def Reduced13Bundles56 : List ReducedBundle54 := Reduced13Data56_00++Reduced13Data56_01++Reduced13Data56_02++Reduced13Data56_03++Reduced13Data56_04++Reduced13Data56_05++Reduced13Data56_06++Reduced13Data56_07++Reduced13Data56_08++Reduced13Data56_09++Reduced13Data56_10++Reduced13Data56_11
theorem Reduced13Audit56 : Reduced13Bundles56.all reducedAudit56=true := by
  simp only [Reduced13Bundles56,List.all_append,Reduced13Data56_00Audit,Reduced13Data56_01Audit,Reduced13Data56_02Audit,Reduced13Data56_03Audit,Reduced13Data56_04Audit,Reduced13Data56_05Audit,Reduced13Data56_06Audit,Reduced13Data56_07Audit,Reduced13Data56_08Audit,Reduced13Data56_09Audit,Reduced13Data56_10Audit,Reduced13Data56_11Audit,Bool.and_self]
theorem Reduced13Compatibility56 (s : Input55) (b : ReducedBundle54) (hb : b∈Reduced13Bundles56)
    (c : Case) (hc : c∈b.cases) (h : Normalized54 s.B s.D s.u (reducedChart54 b c)) : ReducedCompatible54 b.spec c :=
  reducedCompatible56 s b c hc (List.all_eq_true.mp Reduced13Audit56 b hb) h
def Direct13Bundles56 : List R13Bundle := Direct13Data56_00++Direct13Data56_01
theorem Direct13Audit56 : Direct13Bundles56.all direct13Audit56=true := by
  simp only [Direct13Bundles56,List.all_append,Direct13Data56_00Audit,Direct13Data56_01Audit,Bool.and_self]
theorem Direct13Compatibility56 (s : Input55) (b : R13Bundle) (hb : b∈Direct13Bundles56)
    (c : Case) (hc : c∈b.cases) (h : Normalized54 s.B s.D s.u (round13Chart c)) : R13Compatible b c :=
  direct13Compatible56 s b c hc (List.all_eq_true.mp Direct13Audit56 b hb) h
end Stage56
#print axioms Stage56.Alt11Compatibility56
#print axioms Stage56.Reduced13Compatibility56
#print axioms Stage56.Direct13Compatibility56
