import Direct13_54
import Links13_54
import Grouped52
import ReducedPart00_54
import ReducedPart01_54
import ReducedPart02_54
import ReducedPart03_54
import ReducedPart04_54
import ReducedPart05_54
import ReducedPart06_54
import ReducedPart07_54
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def reducedBundles13 : List ReducedBundle54 := reducedPart00 ++ reducedPart01 ++ reducedPart02 ++ reducedPart03 ++ reducedPart04 ++ reducedPart05 ++ reducedPart06 ++ reducedPart07
theorem allReducedChecks13 : reducedBundles13.all reducedChecked54=true := by
  simp only [reducedBundles13,List.all_append,reducedPartOK00,reducedPartOK01,reducedPartOK02,reducedPartOK03,reducedPartOK04,reducedPartOK05,reducedPartOK06,reducedPartOK07,Bool.and_self]
def reducedLabels13 : List Stage50.Chart :=
  reducedBundles13.flatMap fun b => b.cases.map (reducedChart54 b)
def reducedSet13 : Std.HashSet Stage50.Chart := Std.HashSet.ofList reducedLabels13
def linkedLabels13 : Std.HashSet Stage50.Chart := Std.HashSet.ofList (links13_54.map (fun r => tup r.1))
def expected13Set : Std.HashSet Stage50.Chart :=
  Std.HashSet.ofList (((Stage50.r13.zip (Stage50.bits Stage50.f13)).filter (fun x => !x.2)).map Prod.fst)
def combinedLabels13 : List Stage50.Chart := (direct13Cases.map round13Chart)++(links13_54.map (fun r => tup r.1))
theorem allLinksTargets13 : links13_54.all (fun r => reducedSet13.contains (tup r.2))=true := by native_decide
theorem completeCover13 : (Stage50.r13.zip (Stage50.bits Stage50.f13)).all (fun (q,b) =>
    b || direct13Labels.contains q || linkedLabels13.contains q)=true := by native_decide
theorem combinedSubset13 : combinedLabels13.all (fun q => expected13Set.contains q)=true := by native_decide
theorem combinedCount13 : combinedLabels13.length=5500 ∧ (Std.HashSet.ofList combinedLabels13).size=5500 := by native_decide
theorem reducedAllAudits13 : reducedBundles13.all reducedPlanAudit54=true := by native_decide
theorem noReduced13 (good : Stage50.Chart → Prop)
    (hlocal : ∀ b∈reducedBundles13, ∀ c∈b.cases, good (reducedChart54 b c) → ReducedCompatible54 b.spec c)
    (q : Stage50.Chart) (hm : reducedSet13.contains q=true) : ¬good q := by
  intro hg
  have hm' : q∈reducedLabels13 := List.contains_iff_mem.mp (by simpa only [reducedSet13,Std.HashSet.contains_ofList] using hm)
  obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp hm'
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hb'
  have hg' : good (reducedChart54 b c) := by rw [he]; exact hg
  exact checkAnySound54 b.spec c (List.all_eq_true.mp (List.all_eq_true.mp allReducedChecks13 b hb) c hc) (hlocal b hb c hc hg')
theorem round13RejectsCombined (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocalD : ∀ b∈direct13Bundles, ∀ c∈b.cases, good (round13Chart c) → R13Compatible b c)
    (hlocalR : ∀ b∈reducedBundles13, ∀ c∈b.cases, good (reducedChart54 b c) → ReducedCompatible54 b.spec c) :
    Stage50.Rejects good Stage50.r13 Stage50.f13 := by
  intro q hq hg
  have H := List.all_eq_true.mp completeCover13 (q,false) hq
  have hd : direct13Labels.contains q=true ∨ linkedLabels13.contains q=true := by
    simpa [Bool.or_eq_true] using H
  rcases hd with hd|hr
  · exact noDirect13 good hlocalD q hd hg
  · have hm : q∈links13_54.map (fun r => tup r.1) := List.contains_iff_mem.mp (by simpa only [linkedLabels13,Std.HashSet.contains_ofList] using hr)
    obtain ⟨r,hr',he⟩ := List.mem_map.mp hm
    have hv := List.all_eq_true.mp linksValid13 r hr'
    have hred := List.all_eq_true.mp allLinksTargets13 r hr'
    have hgood : good (tup r.1) := by rw [he]; exact hg
    exact noReduced13 good hlocalR _ hred (hproj _ _ hv hgood)
end Stage54
#print axioms Stage54.allReducedChecks13
#print axioms Stage54.allLinksTargets13
#print axioms Stage54.completeCover13
#print axioms Stage54.combinedSubset13
#print axioms Stage54.combinedCount13
#print axioms Stage54.reducedAllAudits13
#print axioms Stage54.noReduced13
#print axioms Stage54.round13RejectsCombined
