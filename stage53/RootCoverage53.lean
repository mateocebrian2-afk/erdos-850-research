import RootCoverage51
import Root04
import Root05
import Root14
import Root16
import Root17
import Root18
import Root19
import Root20
import Root21
import Root22
import Root23
import Root24
import Root25
import Root26
import Root27
import Root28
import Root29
import Root30
import Root31
import Root32
import Root33
import Root34
import Root35
import Root36
import Root37
import Root38
import Root39
import Root40
import Root41
import Root42
import Root43
import Root44
import Root45
import Root46
import Root47
import Root48
import Root49
import Root50
import Root51
import Root52
import Root53
import Root54
import Root55
import Root56
import Root57
import Root58
import Root59
import Root60
namespace Stage53
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def newRoots53 : List Case := casesRoot04 ++ casesRoot05 ++ casesRoot14 ++ casesRoot16 ++ casesRoot17 ++ casesRoot18 ++ casesRoot19 ++ casesRoot20 ++ casesRoot21 ++ casesRoot22 ++ casesRoot23 ++ casesRoot24 ++ casesRoot25 ++ casesRoot26 ++ casesRoot27 ++ casesRoot28 ++ casesRoot29 ++ casesRoot30 ++ casesRoot31 ++ casesRoot32 ++ casesRoot33 ++ casesRoot34 ++ casesRoot35 ++ casesRoot36 ++ casesRoot37 ++ casesRoot38 ++ casesRoot39 ++ casesRoot40 ++ casesRoot41 ++ casesRoot42 ++ casesRoot43 ++ casesRoot44 ++ casesRoot45 ++ casesRoot46 ++ casesRoot47 ++ casesRoot48 ++ casesRoot49 ++ casesRoot50 ++ casesRoot51 ++ casesRoot52 ++ casesRoot53 ++ casesRoot54 ++ casesRoot55 ++ casesRoot56 ++ casesRoot57 ++ casesRoot58 ++ casesRoot59 ++ casesRoot60
theorem newRootChecks53 : newRoots53.all (excluded (makeFields rootPlan) 8)=true := by
  simp only [newRoots53,List.all_append,checkRoot04,checkRoot05,checkRoot14,checkRoot16,checkRoot17,checkRoot18,checkRoot19,checkRoot20,checkRoot21,checkRoot22,checkRoot23,checkRoot24,checkRoot25,checkRoot26,checkRoot27,checkRoot28,checkRoot29,checkRoot30,checkRoot31,checkRoot32,checkRoot33,checkRoot34,checkRoot35,checkRoot36,checkRoot37,checkRoot38,checkRoot39,checkRoot40,checkRoot41,checkRoot42,checkRoot43,checkRoot44,checkRoot45,checkRoot46,checkRoot47,checkRoot48,checkRoot49,checkRoot50,checkRoot51,checkRoot52,checkRoot53,checkRoot54,checkRoot55,checkRoot56,checkRoot57,checkRoot58,checkRoot59,checkRoot60,Bool.and_self]
theorem newRootCount53 : newRoots53.length=18912 := by native_decide
theorem newRootSubset53 : newRoots53.all (fun c => rejectedRoots.contains (rootChart c))=true := by native_decide
theorem combinedDistinct53 : (Std.HashSet.ofList ((checkedRoots++newRoots53).map rootChart)).size=24112 := by native_decide
#print axioms newRootChecks53
#print axioms newRootCount53
#print axioms newRootSubset53
#print axioms combinedDistinct53
end Stage53
