import LiftBridge56
import Scope53
import Scope29_53
namespace Stage56
open Stage51 Stage52 Stage54 Stage55 Stage53
set_option maxHeartbeats 0

def rowAudit56 (q : Stage50.Chart) (rs : Specs) (c : Case) : Bool :=
  ((c.u,Stage50.m q,c.A,c.S%(Stage50.m q/c.A))==q) &&
  validCase c && c.A%35==0 && (scopeSpecs55.contains (Stage50.m q,rs))

theorem rowCompatible56 (s : Input55) (q : Stage50.Chart) (rs : Specs) (c : Case)
    (ha : rowAudit56 q rs c=true) (h : Normalized54 s.B s.D s.u q) :
    ∃ J E, let prep := prepareHybrid c (buildRaw rs)
      Stage52.Compatible c 64 (evaluate c prep.1) prep.2 1 J E := by
  simp only [rowAudit56,Bool.and_eq_true,beq_iff_eq] at ha
  have hc : CaseAligned55 s c (Stage50.m q) := ⟨ha.1.1.2,ha.1.1.1 ▸ h⟩
  exact scopeCompatible55 s c (Stage50.m q) rs (List.contains_iff_mem.mp ha.2) hc
    (Nat.dvd_of_mod_eq_zero ha.1.2)

def Row56 := Stage50.Chart × Specs × Case

def rowRawScope56 (r : Row56) : ScopeEntry :=
  ⟨r.1,buildRaw r.2.1,r.2.2⟩
def rowSpec56 (r : Row56) : SpecScopeEntry :=
  ⟨r.1,r.2.1,r.2.2⟩
end Stage56
#print axioms Stage56.rowCompatible56
