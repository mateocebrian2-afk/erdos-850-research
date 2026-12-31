import AllTables54
import Normalization54
namespace Stage54
open Stage52 Stage53
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
/-- The projective initialization, divisor, fresh refinement and
    reprojection premises are now discharged for actual normalized B,D.
    The local arithmetic compatibility and analytic cap remain explicit. -/
theorem normalizedClosureAll54 (B D U : Nat)
    (h6 : 6∣B) (hBD : B.Coprime D) (hU : U∈([5,7]:List Nat))
    (hB : 0<B) (hcap : B<420000000000)
    (hlocal0 : ∀ c∈initialCases53, Normalized54 B D U (Stage51.rootChart c) →
      ∃ J E, Stage51.Compatible c 8 (Stage51.prepare c (Stage51.makeFields Stage51.rootPlan)) 1 J E)
    (hlocal11D : ∀ c∈direct11Cases, Normalized54 B D U (round11Chart c) →
      ∃ J E, Stage51.Compatible c 8 (Stage51.prepare c (Stage51.makeFields Stage51.roundPlan)) 1 J E)
    (hlocal11R : ∀ b∈reducedBundles11, ∀ c∈b.cases, Normalized54 B D U (reducedChart54 b c) → ReducedCompatible54 b.spec c)
    (hlocal13D : ∀ b∈direct13Bundles, ∀ c∈b.cases, Normalized54 B D U (round13Chart c) → R13Compatible b c)
    (hlocal13R : ∀ b∈reducedBundles13, ∀ c∈b.cases, Normalized54 B D U (reducedChart54 b c) → ReducedCompatible54 b.spec c)
    (hlocalExtra : ∀ e∈extraEntries54, Normalized54 B D U (extraLabel54 e) → ExtraCompatible54 e)
    (hlocal17 : ∀ e∈entries17, Normalized54 B D U e.label → EntryCompatible e)
    (hspecial17 : ∀ e∈specialEntries, Normalized54 B D U e.1 → SpecialCompat e.2)
    (hlocal19 : ∀ e∈entries19, Normalized54 B D U e.label → localCompatible e)
    (hlocal23 : ∀ e∈entries23, Normalized54 B D U e.label → localCompatible e)
    (hlocal29 : ∀ e∈entries29, Normalized54 B D U e.label → localCompatibleSpec e) : False :=
  conditionalClosureAll54 (Normalized54 B D U) B hB hcap
    (normalizedUsed54 B D U) (normalizedDiv54 B D U)
    (normalizedInitial54 B D U h6 hBD hU)
    hlocal0 hlocal11D hlocal11R hlocal13D hlocal13R hlocalExtra
    (normalizedProjection54 B D U)
    hlocal17 hspecial17 hlocal19 hlocal23 hlocal29
end Stage54
#print axioms Stage54.normalizedClosureAll54
