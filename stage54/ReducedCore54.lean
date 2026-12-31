import Fast53
import Dyadic54
import Plans51
import Projection52
import Compose50
namespace Stage54
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def checkAny54 (r : RawPlan) (c : Case) : Bool :=
  (if req54 c.A=64 then excludedFast r 128 c
   else excludedDense r (req54 c.A) 128 c) ||
  excludedDense r 8 128 c

def ReducedCompatible54 (s : Specs) (c : Case) : Prop :=
  ∃ J E, let prep := prepareHybrid c (buildRaw s)
    Stage52.Compatible c 8 (evaluate c prep.1) prep.2 1 J E ∧
    Stage52.Compatible c (req54 c.A) (evaluate c prep.1) prep.2 1 J E

theorem checkAnySound54 (s : Specs) (c : Case)
    (h : checkAny54 (buildRaw s) c=true) : ¬ReducedCompatible54 s c := by
  intro hc
  obtain ⟨J,E,h8,hstrong⟩ := hc
  unfold checkAny54 at h
  rcases Bool.or_eq_true_iff.mp h with h|h
  · by_cases hr : req54 c.A=64
    · rw [if_pos hr] at h
      rw [hr] at hstrong
      exact excludedFastSound (buildRaw s) 128 c h J E hstrong
    · rw [if_neg hr] at h
      exact excludedDenseSound (buildRaw s) (req54 c.A) 128 c h J E hstrong
  · exact excludedDenseSound (buildRaw s) 8 128 c h J E h8

structure ReducedBundle54 where
  period : Nat
  spec : Specs
  cases : List Case

def reducedChecked54 (b : ReducedBundle54) : Bool := b.cases.all (checkAny54 (buildRaw b.spec))

def reducedChart54 (b : ReducedBundle54) (c : Case) : Stage50.Chart :=
  (c.u,b.period,c.A,c.S%(b.period/c.A))

def reducedPlanAudit54 (b : ReducedBundle54) : Bool :=
  let (m,ok) := b.spec.foldl (fun (n,v) (k,ls) =>
    (n*k,v && k>0 && ls.all (fun (l,g) => l>3 && l<100000000 && g>1 && g<l &&
      (n*k)%(l-1)==0 && n%(l-1)!=0))) (1,true)
  ok && m==b.period && b.cases.all (fun c => validCase c && m%c.A==0)

end Stage54
#print axioms Stage54.checkAnySound54
