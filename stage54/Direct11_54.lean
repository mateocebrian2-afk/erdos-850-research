import Compose50
import Sound51
import Alt11DirectPart00
import Alt11DirectPart01
import Alt11DirectPart02
import Alt11DirectPart03
import Alt11DirectPart04
import Alt11DirectPart05
import Alt11DirectPart06
import Alt11DirectPart07
import Alt11DirectPart08
import Alt11DirectPart09
import Alt11DirectPart10
namespace Stage54
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def direct11Cases : List Case := alt11DirectPart00 ++ alt11DirectPart01 ++ alt11DirectPart02 ++ alt11DirectPart03 ++ alt11DirectPart04 ++ alt11DirectPart05 ++ alt11DirectPart06 ++ alt11DirectPart07 ++ alt11DirectPart08 ++ alt11DirectPart09 ++ alt11DirectPart10
theorem direct11Checked : direct11Cases.all (excluded (makeFields roundPlan) 8)=true := by
  simp only [direct11Cases,List.all_append,alt11DirectPartOK00,alt11DirectPartOK01,alt11DirectPartOK02,alt11DirectPartOK03,alt11DirectPartOK04,alt11DirectPartOK05,alt11DirectPartOK06,alt11DirectPartOK07,alt11DirectPartOK08,alt11DirectPartOK09,alt11DirectPartOK10,Bool.and_self]
def round11Chart (c : Case) : Stage50.Chart := (c.u,665280,c.A,c.S%(665280/c.A))
def direct11Labels : Std.HashSet Stage50.Chart := Std.HashSet.ofList (direct11Cases.map round11Chart)
theorem direct11Count : direct11Cases.length=40437 ∧ direct11Labels.size=40437 := by native_decide
theorem noDirect11 (good : Stage50.Chart → Prop)
    (hlocal : ∀ c∈direct11Cases, good (round11Chart c) →
      ∃ J E, Compatible c 8 (prepare c (makeFields roundPlan)) 1 J E)
    (q : Stage50.Chart) (hm : direct11Labels.contains q=true) : ¬good q := by
  intro hg
  have hm' : q∈(direct11Cases.map round11Chart) := List.contains_iff_mem.mp (by simpa only [direct11Labels,Std.HashSet.contains_ofList] using hm)
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm'
  have hg' : good (round11Chart c) := by rw [he]; exact hg
  obtain ⟨J,E,hC⟩ := hlocal c hc hg'
  exact exclusionSound (makeFields roundPlan) 8 c (List.all_eq_true.mp direct11Checked c hc) J E hC
end Stage54
#print axioms Stage54.direct11Checked
#print axioms Stage54.direct11Count
#print axioms Stage54.noDirect11
