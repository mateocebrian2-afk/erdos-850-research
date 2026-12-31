import FreshChain54
import Combined11_54
import Combined13_54
import Extra54
import InitialClosure53
namespace Stage54
open Stage52 Stage53
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- All eight finite rejection tables are established by the actual
    checked certificates. The remaining premises are structural:
    arithmetic-to-local compatibility, chart transport/initialization,
    the seven required refinements, divisor condition and analytic cap.
    There is no unproved finite exclusion-table premise. -/
theorem conditionalClosureAll54 (good : Stage50.Chart → Prop) (B : Nat)
    (hB : 0<B) (hcap : B<420000000000)
    (href : RefinesUsed54 good) (hdiv : ∀ c, good c → Stage50.A c∣B)
    (hstart : ∃ c, c∈Stage50.init ∧ good c)
    (hlocal0 : ∀ c∈initialCases53, good (Stage51.rootChart c) →
      ∃ J E, Stage51.Compatible c 8 (Stage51.prepare c (Stage51.makeFields Stage51.rootPlan)) 1 J E)
    (hlocal11D : ∀ c∈direct11Cases, good (round11Chart c) →
      ∃ J E, Stage51.Compatible c 8 (Stage51.prepare c (Stage51.makeFields Stage51.roundPlan)) 1 J E)
    (hlocal11R : ∀ b∈reducedBundles11, ∀ c∈b.cases, good (reducedChart54 b c) → ReducedCompatible54 b.spec c)
    (hlocal13D : ∀ b∈direct13Bundles, ∀ c∈b.cases, good (round13Chart c) → R13Compatible b c)
    (hlocal13R : ∀ b∈reducedBundles13, ∀ c∈b.cases, good (reducedChart54 b c) → ReducedCompatible54 b.spec c)
    (hlocalExtra : ∀ e∈extraEntries54, good (extraLabel54 e) → ExtraCompatible54 e)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocal17 : ∀ e∈entries17, good e.label → EntryCompatible e)
    (hspecial17 : ∀ e∈specialEntries, good e.1 → SpecialCompat e.2)
    (hlocal19 : ∀ e∈entries19, good e.label → localCompatible e)
    (hlocal23 : ∀ e∈entries23, good e.label → localCompatible e)
    (hlocal29 : ∀ e∈entries29, good e.label → localCompatibleSpec e) : False := by
  obtain ⟨h17,h19,h23,h29⟩ := mainProjectionPremises53 good hproj hlocal17 hspecial17 hlocal19 hlocal23 hlocal29
  exact conditionalClosureAt54 good B hB hcap href hdiv hstart
    (initialRejectsFromChecks53 good hlocal0)
    (round11RejectsCombined good hproj hlocal11D hlocal11R)
    (round13RejectsCombined good hproj hlocal13D hlocal13R)
    (extraRejectsFromChecks54 good hlocalExtra) h17 h19 h23 h29
end Stage54
#print axioms Stage54.conditionalClosureAll54
