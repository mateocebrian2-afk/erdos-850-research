import MainClosure53
import Initial53
namespace Stage53
open Stage52
theorem conditionalClosureWithInitial53 (good : Stage50.Chart → Prop) (B : Nat)
    (hB : 0<B) (hcap : B<420000000000)
    (href : Stage50.Refines good) (hdiv : ∀ c, good c → Stage50.A c∣B)
    (hstart : ∃ c, c∈Stage50.init ∧ good c)
    (hlocal0 : ∀ c∈initialCases53, good (Stage51.rootChart c) →
      ∃ J E, Stage51.Compatible c 8 (Stage51.prepare c (Stage51.makeFields Stage51.rootPlan)) 1 J E)
    (h11 : Stage50.Rejects good Stage50.r11 Stage50.f11)
    (h13 : Stage50.Rejects good Stage50.r13 Stage50.f13)
    (hx : Stage50.Rejects good Stage50.extras17 Stage50.fextra)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocal17 : ∀ e∈entries17, good e.label → EntryCompatible e)
    (hspecial17 : ∀ e∈specialEntries, good e.1 → SpecialCompat e.2)
    (hlocal19 : ∀ e∈entries19, good e.label → localCompatible e)
    (hlocal23 : ∀ e∈entries23, good e.label → localCompatible e)
    (hlocal29 : ∀ e∈entries29, good e.label → localCompatibleSpec e) : False :=
  conditionalClosure53 good B hB hcap href hdiv hstart (initialRejectsFromChecks53 good hlocal0) h11 h13 hx hproj hlocal17 hspecial17 hlocal19 hlocal23 hlocal29
end Stage53
#print axioms Stage53.conditionalClosureWithInitial53
