import Direct11_54
import Links11_54
import Grouped52
import Alt11Part00_54
import Alt11Part01_54
import Alt11Part02_54
import Alt11Part03_54
import Alt11Part04_54
import Alt11Part05_54
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def reducedBundles11 : List ReducedBundle54 := alt11Part00 ++ alt11Part01 ++ alt11Part02 ++ alt11Part03 ++ alt11Part04 ++ alt11Part05
theorem allReducedChecks11 : reducedBundles11.all reducedChecked54=true := by
  simp only [reducedBundles11,List.all_append,alt11PartOK00,alt11PartOK01,alt11PartOK02,alt11PartOK03,alt11PartOK04,alt11PartOK05,Bool.and_self]
def reducedLabels11 : List Stage50.Chart :=
  reducedBundles11.flatMap fun b => b.cases.map (reducedChart54 b)
def reducedSet11 : Std.HashSet Stage50.Chart := Std.HashSet.ofList reducedLabels11
def linkedLabels11 : Std.HashSet Stage50.Chart := Std.HashSet.ofList (links11_54.map (fun r => tup r.1))
def expected11Set : Std.HashSet Stage50.Chart :=
  Std.HashSet.ofList (((Stage50.r11.zip (Stage50.bits Stage50.f11)).filter (fun x => !x.2)).map Prod.fst)
def combinedLabels11 : List Stage50.Chart := (direct11Cases.map round11Chart)++(links11_54.map (fun r => tup r.1))
theorem allLinksTargets11 : links11_54.all (fun r => reducedSet11.contains (tup r.2))=true := by native_decide
theorem completeCover11 : (Stage50.r11.zip (Stage50.bits Stage50.f11)).all (fun (q,b) =>
    b || direct11Labels.contains q || linkedLabels11.contains q)=true := by native_decide
theorem combinedSubset11 : combinedLabels11.all (fun q => expected11Set.contains q)=true := by native_decide
theorem combinedCount11 : combinedLabels11.length=42037 ∧ (Std.HashSet.ofList combinedLabels11).size=42037 := by native_decide
theorem reducedAllAudits11 : reducedBundles11.all reducedPlanAudit54=true := by native_decide
theorem noReduced11 (good : Stage50.Chart → Prop)
    (hlocal : ∀ b∈reducedBundles11, ∀ c∈b.cases, good (reducedChart54 b c) → ReducedCompatible54 b.spec c)
    (q : Stage50.Chart) (hm : reducedSet11.contains q=true) : ¬good q := by
  intro hg
  have hm' : q∈reducedLabels11 := List.contains_iff_mem.mp (by simpa only [reducedSet11,Std.HashSet.contains_ofList] using hm)
  obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp hm'
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hb'
  have hg' : good (reducedChart54 b c) := by rw [he]; exact hg
  exact checkAnySound54 b.spec c (List.all_eq_true.mp (List.all_eq_true.mp allReducedChecks11 b hb) c hc) (hlocal b hb c hc hg')
theorem round11RejectsCombined (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocalD : ∀ c∈direct11Cases, good (round11Chart c) →
      ∃ J E, Stage51.Compatible c 8 (Stage51.prepare c (Stage51.makeFields Stage51.roundPlan)) 1 J E)
    (hlocalR : ∀ b∈reducedBundles11, ∀ c∈b.cases, good (reducedChart54 b c) → ReducedCompatible54 b.spec c) :
    Stage50.Rejects good Stage50.r11 Stage50.f11 := by
  intro q hq hg
  have H := List.all_eq_true.mp completeCover11 (q,false) hq
  have hd : direct11Labels.contains q=true ∨ linkedLabels11.contains q=true := by
    simpa [Bool.or_eq_true] using H
  rcases hd with hd|hr
  · exact noDirect11 good hlocalD q hd hg
  · have hm : q∈links11_54.map (fun r => tup r.1) := List.contains_iff_mem.mp (by simpa only [linkedLabels11,Std.HashSet.contains_ofList] using hr)
    obtain ⟨r,hr',he⟩ := List.mem_map.mp hm
    have hv := List.all_eq_true.mp linksValid11 r hr'
    have hred := List.all_eq_true.mp allLinksTargets11 r hr'
    have hgood : good (tup r.1) := by rw [he]; exact hg
    exact noReduced11 good hlocalR _ hred (hproj _ _ hv hgood)
end Stage54
#print axioms Stage54.allReducedChecks11
#print axioms Stage54.allLinksTargets11
#print axioms Stage54.completeCover11
#print axioms Stage54.combinedSubset11
#print axioms Stage54.combinedCount11
#print axioms Stage54.reducedAllAudits11
#print axioms Stage54.noReduced11
#print axioms Stage54.round11RejectsCombined
