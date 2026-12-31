import CombinedProof56
import ScopeDataProof56
import Scope17Closure56
import ExtraBridge56
namespace Stage56
open Stage51 Stage52 Stage53 Stage54 Stage55
set_option maxHeartbeats 0

/-- Only the truth of the previously evaluated Boolean rejection tables
    remains as a finite computational input. All arithmetic compatibility,
    coverage, normalization, refinement, and projection implications
    are now established independently of these Boolean truth values. -/
structure FiniteChecks56 : Prop where
  roots : RootChecks56
  round11direct : RoundChecks56
  round11reduced : ReducedChecks56 Alt11Bundles56
  round13direct : Direct13Checks56
  round13reduced : ReducedChecks56 Reduced13Bundles56
  scope19 : ScopeChecks56 19
  scope23 : ScopeChecks56 23
  scope29 : ScopeChecks56 29

theorem arithmeticClosure56 (s : Input55) (hc : FiniteChecks56)
    (hcap : s.B<420000000000) : False := by
  have hB : 0<s.B := by
    by_contra! h
    have hz : s.B=0 := by omega
    have H := s.bFactor
    rw [hz,zero_mul] at H
    exact (Nat.ne_of_gt s.bpos) H.symm
  have hU : s.u∈([5,7]:List Nat) := by
    rcases s.uSmall with h|h <;> simp [h]
  exact conditionalClosureAt54 (Normalized54 s.B s.D s.u) s.B hB hcap
    (normalizedUsed54 s.B s.D s.u) (normalizedDiv54 s.B s.D s.u)
    (normalizedInitial54 s.B s.D s.u s.norm6 s.normCop hU)
    (rootRejects56 s hc.roots)
    (reject11_56 s hc.round11direct hc.round11reduced)
    (reject13_56 s hc.round13direct hc.round13reduced)
    (extraRejectsArithmetic56 s)
    (period17Arithmetic56 s)
    (scope19Rejects56 s hc.scope19)
    (scope23Rejects56 s hc.scope23)
    (scope29Rejects56 s hc.scope29)

end Stage56
#print axioms Stage56.arithmeticClosure56
