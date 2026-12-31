import RootRoundProof56
import RoundData56
import Links11_54
import Links13_54
namespace Stage56
open Stage51 Stage52 Stage54 Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def reducedLabels56 (bs : List ReducedBundle54) := bs.flatMap (fun b => b.cases.map (reducedChart54 b))
def reducedSet56 (bs : List ReducedBundle54) := Std.HashSet.ofList (reducedLabels56 bs)
def linkedSet56 (ls : List (Stage52.Chart×Stage52.Chart)) := Std.HashSet.ofList (ls.map (fun r => tup r.1))
def direct13Set56 := Std.HashSet.ofList (Direct13Bundles56.flatMap (fun b => b.cases.map round13Chart))

def ReducedChecks56 (bs : List ReducedBundle54) : Prop := bs.all reducedChecked54=true
def Direct13Checks56 : Prop := Direct13Bundles56.all r13Checked=true

theorem noReduced56 (s : Input55) (bs : List ReducedBundle54)
    (hc : ReducedChecks56 bs) (ha : bs.all reducedAudit56=true)
    (q : Stage50.Chart) (hm : (reducedSet56 bs).contains q=true) : ¬Normalized54 s.B s.D s.u q := by
  intro hg
  have hm' : q∈reducedLabels56 bs := List.contains_iff_mem.mp (by simpa only [reducedSet56,Std.HashSet.contains_ofList] using hm)
  obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp hm'
  obtain ⟨c,hc',he⟩ := List.mem_map.mp hb'
  have hg' : Normalized54 s.B s.D s.u (reducedChart54 b c) := by rw [he];exact hg
  exact checkAnySound54 b.spec c (List.all_eq_true.mp (List.all_eq_true.mp hc b hb) c hc')
    (reducedCompatible56 s b c hc' (List.all_eq_true.mp ha b hb) hg')

theorem noDirect13_56 (s : Input55) (hc : Direct13Checks56)
    (q : Stage50.Chart) (hm : direct13Set56.contains q=true) : ¬Normalized54 s.B s.D s.u q := by
  intro hg
  have hm' : q∈Direct13Bundles56.flatMap (fun b => b.cases.map round13Chart) :=
    List.contains_iff_mem.mp (by simpa only [direct13Set56,Std.HashSet.contains_ofList] using hm)
  obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp hm'
  obtain ⟨c,hc',he⟩ := List.mem_map.mp hb'
  have hgood : Normalized54 s.B s.D s.u (round13Chart c) := by rw [he];exact hg
  obtain ⟨J,E,hC⟩ := Direct13Compatibility56 s b hb c hc' hgood
  exact excludedDenseSound (buildRaw b.spec) b.req 128 c
    (List.all_eq_true.mp (List.all_eq_true.mp hc b hb) c hc') J E hC

theorem coverCombined56 (s : Input55) (rs : List Stage50.Chart) (flags : String)
    (direct : Std.HashSet Stage50.Chart) (bs : List ReducedBundle54) (ls : List (Stage52.Chart×Stage52.Chart))
    (hcover : (rs.zip (Stage50.bits flags)).all (fun (q,b) => b || direct.contains q || (linkedSet56 ls).contains q)=true)
    (hlvalid : ls.all (fun (p,q) => validProjection p q)=true)
    (hltarg : ls.all (fun r => (reducedSet56 bs).contains (tup r.2))=true)
    (hdir : ∀ q, direct.contains q=true → ¬Normalized54 s.B s.D s.u q)
    (hred : ∀ q, (reducedSet56 bs).contains q=true → ¬Normalized54 s.B s.D s.u q) :
    Stage50.Rejects (Normalized54 s.B s.D s.u) rs flags := by
  intro q hq hg
  have H := List.all_eq_true.mp hcover (q,false) hq
  have hd : direct.contains q=true ∨ (linkedSet56 ls).contains q=true := by simpa [Bool.or_eq_true] using H
  rcases hd with hd|hr
  · exact hdir q hd hg
  · have hm : q∈ls.map (fun r => tup r.1) :=
      List.contains_iff_mem.mp (by simpa only [linkedSet56,Std.HashSet.contains_ofList] using hr)
    obtain ⟨r,hr',he⟩ := List.mem_map.mp hm
    have hv := List.all_eq_true.mp hlvalid r hr'
    have hred' := List.all_eq_true.mp hltarg r hr'
    have hgood : Normalized54 s.B s.D s.u (tup r.1) := by rw [he];exact hg
    exact hred _ hred' (normalizedProjection54 s.B s.D s.u _ _ hv hgood)

theorem links11Targets56 : links11_54.all (fun r => (reducedSet56 Alt11Bundles56).contains (tup r.2))=true := by native_decide
theorem links13Targets56 : links13_54.all (fun r => (reducedSet56 Reduced13Bundles56).contains (tup r.2))=true := by native_decide
theorem combinedCover11_56 : (Stage50.r11.zip (Stage50.bits Stage50.f11)).all
    (fun (q,b) => b || roundLabels56.contains q || (linkedSet56 links11_54).contains q)=true := by native_decide
theorem combinedCover13_56 : (Stage50.r13.zip (Stage50.bits Stage50.f13)).all
    (fun (q,b) => b || direct13Set56.contains q || (linkedSet56 links13_54).contains q)=true := by native_decide

theorem reject11_56 (s : Input55) (hd : RoundChecks56) (hr : ReducedChecks56 Alt11Bundles56) :
    Stage50.Rejects (Normalized54 s.B s.D s.u) Stage50.r11 Stage50.f11 :=
  coverCombined56 s _ _ _ _ _ combinedCover11_56 linksValid11 links11Targets56
    (roundDirectReject56 s hd) (noReduced56 s _ hr Alt11Audit56)

theorem reject13_56 (s : Input55) (hd : Direct13Checks56) (hr : ReducedChecks56 Reduced13Bundles56) :
    Stage50.Rejects (Normalized54 s.B s.D s.u) Stage50.r13 Stage50.f13 :=
  coverCombined56 s _ _ _ _ _ combinedCover13_56 linksValid13 links13Targets56
    (noDirect13_56 s hd) (noReduced56 s _ hr Reduced13Audit56)
end Stage56
#print axioms Stage56.links11Targets56
#print axioms Stage56.links13Targets56
#print axioms Stage56.combinedCover11_56
#print axioms Stage56.combinedCover13_56
#print axioms Stage56.reject11_56
#print axioms Stage56.reject13_56
