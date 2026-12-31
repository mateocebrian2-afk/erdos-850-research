import RootCoverage51
import Compose50
import Sound51
import Root00
import Root01
import Root02
import Root03
import Root04
import Root05
import Root06
import Root07
import Root08
import Root09
import Root10
import Root11
import Root12
import Root13
import Root14
import Root15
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
def initialPart0 : List Case := casesRoot00 ++ casesRoot01 ++ casesRoot02 ++ casesRoot03 ++ casesRoot04 ++ casesRoot05 ++ casesRoot06 ++ casesRoot07 ++ casesRoot08 ++ casesRoot09
theorem initialPartOK0 : initialPart0.all (excluded (makeFields rootPlan) 8)=true := by
  simp only [initialPart0,List.all_append,checkRoot00,checkRoot01,checkRoot02,checkRoot03,checkRoot04,checkRoot05,checkRoot06,checkRoot07,checkRoot08,checkRoot09,Bool.and_self]
def initialPart1 : List Case := casesRoot10 ++ casesRoot11 ++ casesRoot12 ++ casesRoot13 ++ casesRoot14 ++ casesRoot15 ++ casesRoot16 ++ casesRoot17 ++ casesRoot18 ++ casesRoot19
theorem initialPartOK1 : initialPart1.all (excluded (makeFields rootPlan) 8)=true := by
  simp only [initialPart1,List.all_append,checkRoot10,checkRoot11,checkRoot12,checkRoot13,checkRoot14,checkRoot15,checkRoot16,checkRoot17,checkRoot18,checkRoot19,Bool.and_self]
def initialPart2 : List Case := casesRoot20 ++ casesRoot21 ++ casesRoot22 ++ casesRoot23 ++ casesRoot24 ++ casesRoot25 ++ casesRoot26 ++ casesRoot27 ++ casesRoot28 ++ casesRoot29
theorem initialPartOK2 : initialPart2.all (excluded (makeFields rootPlan) 8)=true := by
  simp only [initialPart2,List.all_append,checkRoot20,checkRoot21,checkRoot22,checkRoot23,checkRoot24,checkRoot25,checkRoot26,checkRoot27,checkRoot28,checkRoot29,Bool.and_self]
def initialPart3 : List Case := casesRoot30 ++ casesRoot31 ++ casesRoot32 ++ casesRoot33 ++ casesRoot34 ++ casesRoot35 ++ casesRoot36 ++ casesRoot37 ++ casesRoot38 ++ casesRoot39
theorem initialPartOK3 : initialPart3.all (excluded (makeFields rootPlan) 8)=true := by
  simp only [initialPart3,List.all_append,checkRoot30,checkRoot31,checkRoot32,checkRoot33,checkRoot34,checkRoot35,checkRoot36,checkRoot37,checkRoot38,checkRoot39,Bool.and_self]
def initialPart4 : List Case := casesRoot40 ++ casesRoot41 ++ casesRoot42 ++ casesRoot43 ++ casesRoot44 ++ casesRoot45 ++ casesRoot46 ++ casesRoot47 ++ casesRoot48 ++ casesRoot49
theorem initialPartOK4 : initialPart4.all (excluded (makeFields rootPlan) 8)=true := by
  simp only [initialPart4,List.all_append,checkRoot40,checkRoot41,checkRoot42,checkRoot43,checkRoot44,checkRoot45,checkRoot46,checkRoot47,checkRoot48,checkRoot49,Bool.and_self]
def initialPart5 : List Case := casesRoot50 ++ casesRoot51 ++ casesRoot52 ++ casesRoot53 ++ casesRoot54 ++ casesRoot55 ++ casesRoot56 ++ casesRoot57 ++ casesRoot58 ++ casesRoot59
theorem initialPartOK5 : initialPart5.all (excluded (makeFields rootPlan) 8)=true := by
  simp only [initialPart5,List.all_append,checkRoot50,checkRoot51,checkRoot52,checkRoot53,checkRoot54,checkRoot55,checkRoot56,checkRoot57,checkRoot58,checkRoot59,Bool.and_self]
def initialPart6 : List Case := casesRoot60
theorem initialPartOK6 : initialPart6.all (excluded (makeFields rootPlan) 8)=true := by
  simp only [initialPart6,List.all_append,checkRoot60,Bool.and_self]
def initialCases53 : List Case := initialPart0 ++ initialPart1 ++ initialPart2 ++ initialPart3 ++ initialPart4 ++ initialPart5 ++ initialPart6
theorem initialChecks53 : initialCases53.all (excluded (makeFields rootPlan) 8)=true := by
  simp only [initialCases53,List.all_append,initialPartOK0,initialPartOK1,initialPartOK2,initialPartOK3,initialPartOK4,initialPartOK5,initialPartOK6,Bool.and_self]
def initialLabels53 := Std.HashSet.ofList (initialCases53.map rootChart)
theorem initialCounts53 : initialCases53.length=24112 ∧ initialLabels53.size=24112 := by native_decide
theorem initialCover53 : (Stage50.init.zip (Stage50.bits Stage50.f0)).all (fun (q,b) => b || initialLabels53.contains q)=true := by native_decide
theorem initialSubset53 : initialCases53.all (fun c => rejectedRoots.contains (rootChart c))=true := by native_decide
theorem initialRejectsFromChecks53 (good : Stage50.Chart → Prop)
    (hlocal : ∀ c∈initialCases53, good (rootChart c) →
      ∃ J E, Compatible c 8 (prepare c (makeFields rootPlan)) 1 J E) :
    Stage50.Rejects good Stage50.init Stage50.f0 := by
  intro q hq hg
  have H := List.all_eq_true.mp initialCover53 (q,false) hq
  have hm : initialLabels53.contains q=true := by simpa using H
  have hm' : q∈(initialCases53.map rootChart) := List.contains_iff_mem.mp (by simpa only [initialLabels53,Std.HashSet.contains_ofList] using hm)
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm'
  have hg' : good (rootChart c) := by rw [he]; exact hg
  obtain ⟨J,E,hC⟩ := hlocal c hc hg'
  exact exclusionSound (makeFields rootPlan) 8 c (List.all_eq_true.mp initialChecks53 c hc) J E hC
end Stage53
#print axioms Stage53.initialChecks53
#print axioms Stage53.initialCounts53
#print axioms Stage53.initialCover53
#print axioms Stage53.initialSubset53
#print axioms Stage53.initialRejectsFromChecks53
