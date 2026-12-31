import Results44
namespace Erdos850.N44
set_option maxHeartbeats 0 in
theorem oldRepresentative5 :
    oldCheck 1890 23 5 20863 20352 = true ∧
    20352%64=0 ∧ Nat.Coprime 20863 1890 ∧
    20863%5≠0 ∧ 20863%7≠0 ∧
    20790*23 ≡ 29*1890 [MOD 60480] := by native_decide
set_option maxHeartbeats 0 in
theorem oldRepresentative7 :
    oldCheck 1890 19 7 36713 46848 = true ∧
    46848%64=0 ∧ Nat.Coprime 36713 1890 ∧
    36713%5≠0 ∧ 36713%7≠0 ∧
    20790*19 ≡ 17*1890 [MOD 60480] := by native_decide
end Erdos850.N44
#print axioms Erdos850.N44.oldRepresentative5
#print axioms Erdos850.N44.oldRepresentative7
