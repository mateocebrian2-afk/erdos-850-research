import FinalChain50
import Certified17_53
import Certified19_53
import Certified23_53
import Certified29_53
namespace Stage53
open Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- All four main projection rejection tables are derived from actual
    checked finite certificates. Only the arithmetic-to-compatibility
    and reprojection bridges remain hypotheses for them. -/
theorem mainProjectionPremises53 (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocal17 : ∀ e∈entries17, good e.label → EntryCompatible e)
    (hspecial17 : ∀ e∈specialEntries, good e.1 → SpecialCompat e.2)
    (hlocal19 : ∀ e∈entries19, good e.label → localCompatible e)
    (hlocal23 : ∀ e∈entries23, good e.label → localCompatible e)
    (hlocal29 : ∀ e∈entries29, good e.label → localCompatibleSpec e) :
    Stage50.ProjRejects good Stage50.base17 17 Stage50.f17 ∧
    Stage50.ProjRejects good Stage50.roots12 19 Stage50.f19 ∧
    Stage50.ProjRejects good Stage50.roots12 23 Stage50.f23 ∧
    Stage50.ProjRejects good Stage50.roots12 29 Stage50.f29 :=
  ⟨period17FromCertificates good hproj hlocal17 hspecial17,
   period19FromCertificates good hproj hlocal19,
   period23FromCertificates good hproj hlocal23,
   period29FromCertificates good hproj hlocal29⟩

/-- The finite main projections no longer appear as unproved table premises.
    Early bulk sieve tables, the extra-lift compatibility, actual solution
    structural bridge and the Matveev cap are still explicit assumptions. -/
theorem conditionalClosure53 (good : Stage50.Chart → Prop) (B : Nat)
    (hB : 0<B) (hcap : B<420000000000)
    (href : Stage50.Refines good) (hdiv : ∀ c, good c → Stage50.A c∣B)
    (hstart : ∃ c, c∈Stage50.init ∧ good c)
    (h0 : Stage50.Rejects good Stage50.init Stage50.f0)
    (h11 : Stage50.Rejects good Stage50.r11 Stage50.f11)
    (h13 : Stage50.Rejects good Stage50.r13 Stage50.f13)
    (hx : Stage50.Rejects good Stage50.extras17 Stage50.fextra)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocal17 : ∀ e∈entries17, good e.label → EntryCompatible e)
    (hspecial17 : ∀ e∈specialEntries, good e.1 → SpecialCompat e.2)
    (hlocal19 : ∀ e∈entries19, good e.label → localCompatible e)
    (hlocal23 : ∀ e∈entries23, good e.label → localCompatible e)
    (hlocal29 : ∀ e∈entries29, good e.label → localCompatibleSpec e) : False := by
  obtain ⟨h17,h19,h23,h29⟩ := mainProjectionPremises53 good hproj hlocal17 hspecial17 hlocal19 hlocal23 hlocal29
  exact Stage50.conditionalClosure good B hB hcap href hdiv hstart h0 h11 h13 hx h17 h19 h23 h29

end Stage53
#print axioms Stage53.mainProjectionPremises53
#print axioms Stage53.conditionalClosure53
