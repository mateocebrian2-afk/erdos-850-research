import Round13Core54
import Round13Batch000
import Round13Batch001
import Round13Batch002
import Round13Batch003
import Round13Batch004
import Round13Batch005
import Round13Batch006
import Round13Batch007
import Round13Batch008
import Round13Batch009
import Round13Batch010
import Round13Batch011
import Round13Batch012
import Round13Batch013
import Round13Batch014
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem cSpecRound13Batch000 : r13Checked ⟨Round13Batch000.spec,8,Round13Batch000.cases⟩=true := Round13Batch000.checked
theorem cSpecRound13Batch001 : r13Checked ⟨Round13Batch001.spec,8,Round13Batch001.cases⟩=true := Round13Batch001.checked
theorem cSpecRound13Batch002 : r13Checked ⟨Round13Batch002.spec,8,Round13Batch002.cases⟩=true := Round13Batch002.checked
theorem cSpecRound13Batch003 : r13Checked ⟨Round13Batch003.spec,8,Round13Batch003.cases⟩=true := Round13Batch003.checked
theorem cSpecRound13Batch004 : r13Checked ⟨Round13Batch004.spec,8,Round13Batch004.cases⟩=true := Round13Batch004.checked
theorem cSpecRound13Batch005 : r13Checked ⟨Round13Batch005.spec,8,Round13Batch005.cases⟩=true := Round13Batch005.checked
theorem cSpecRound13Batch006 : r13Checked ⟨Round13Batch006.spec,8,Round13Batch006.cases⟩=true := Round13Batch006.checked
theorem cSpecRound13Batch007 : r13Checked ⟨Round13Batch007.spec,8,Round13Batch007.cases⟩=true := Round13Batch007.checked
theorem cSpecRound13Batch008 : r13Checked ⟨Round13Batch008.spec,8,Round13Batch008.cases⟩=true := Round13Batch008.checked
theorem cSpecRound13Batch009 : r13Checked ⟨Round13Batch009.spec,8,Round13Batch009.cases⟩=true := Round13Batch009.checked
theorem cSpecRound13Batch010 : r13Checked ⟨Round13Batch010.spec,8,Round13Batch010.cases⟩=true := Round13Batch010.checked
theorem cSpecRound13Batch011 : r13Checked ⟨Round13Batch011.spec,8,Round13Batch011.cases⟩=true := Round13Batch011.checked
theorem cSpecRound13Batch012 : r13Checked ⟨Round13Batch012.spec,8,Round13Batch012.cases⟩=true := Round13Batch012.checked
theorem cSpecRound13Batch013 : r13Checked ⟨Round13Batch013.spec,8,Round13Batch013.cases⟩=true := Round13Batch013.checked
theorem cSpecRound13Batch014 : r13Checked ⟨Round13Batch014.spec,8,Round13Batch014.cases⟩=true := Round13Batch014.checked
def direct13Bundles : List R13Bundle := [⟨Round13Batch000.spec,8,Round13Batch000.cases⟩,⟨Round13Batch001.spec,8,Round13Batch001.cases⟩,⟨Round13Batch002.spec,8,Round13Batch002.cases⟩,⟨Round13Batch003.spec,8,Round13Batch003.cases⟩,⟨Round13Batch004.spec,8,Round13Batch004.cases⟩,⟨Round13Batch005.spec,8,Round13Batch005.cases⟩,⟨Round13Batch006.spec,8,Round13Batch006.cases⟩,⟨Round13Batch007.spec,8,Round13Batch007.cases⟩,⟨Round13Batch008.spec,8,Round13Batch008.cases⟩,⟨Round13Batch009.spec,8,Round13Batch009.cases⟩,⟨Round13Batch010.spec,8,Round13Batch010.cases⟩,⟨Round13Batch011.spec,8,Round13Batch011.cases⟩,⟨Round13Batch012.spec,8,Round13Batch012.cases⟩,⟨Round13Batch013.spec,8,Round13Batch013.cases⟩,⟨Round13Batch014.spec,8,Round13Batch014.cases⟩]
theorem direct13Checked : direct13Bundles.all r13Checked=true := by
  simp only [direct13Bundles,List.all_cons,List.all_nil,cSpecRound13Batch000,cSpecRound13Batch001,cSpecRound13Batch002,cSpecRound13Batch003,cSpecRound13Batch004,cSpecRound13Batch005,cSpecRound13Batch006,cSpecRound13Batch007,cSpecRound13Batch008,cSpecRound13Batch009,cSpecRound13Batch010,cSpecRound13Batch011,cSpecRound13Batch012,cSpecRound13Batch013,cSpecRound13Batch014,Bool.and_self]
def direct13Cases : List Case := direct13Bundles.flatMap R13Bundle.cases
def direct13Labels : Std.HashSet Stage50.Chart := Std.HashSet.ofList (direct13Cases.map round13Chart)
theorem direct13Count : direct13Cases.length=446 ∧ direct13Labels.size=446 := by native_decide
theorem direct13ReqAudit : direct13Bundles.all (fun b => b.cases.all (fun c => b.req==8 || b.req==req54 c.A))=true := by native_decide
theorem direct13PlanAudit : direct13Bundles.all (fun b => planAudit13 b.spec)=true := by native_decide
theorem noDirect13 (good : Stage50.Chart → Prop)
    (hlocal : ∀ b∈direct13Bundles, ∀ c∈b.cases, good (round13Chart c) → R13Compatible b c)
    (q : Stage50.Chart) (hm : direct13Labels.contains q=true) : ¬good q := by
  intro hg
  have hm' : q∈(direct13Cases.map round13Chart) := List.contains_iff_mem.mp (by simpa only [direct13Labels,Std.HashSet.contains_ofList] using hm)
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm'
  obtain ⟨b,hb,hbc⟩ := List.mem_flatMap.mp hc
  have hg' : good (round13Chart c) := by rw [he]; exact hg
  obtain ⟨J,E,hC⟩ := hlocal b hb c hbc hg'
  have hc' := List.all_eq_true.mp direct13Checked b hb
  have hcheck := List.all_eq_true.mp hc' c hbc
  exact excludedDenseSound (buildRaw b.spec) b.req 128 c hcheck J E hC
end Stage54
#print axioms Stage54.direct13Checked
#print axioms Stage54.direct13Count
#print axioms Stage54.direct13ReqAudit
#print axioms Stage54.direct13PlanAudit
#print axioms Stage54.noDirect13
