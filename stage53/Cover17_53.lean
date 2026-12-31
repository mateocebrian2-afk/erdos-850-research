import Common17_52
import Verified52
namespace Stage53
open Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def rejected17 : List Stage50.Chart :=
  rejected (Stage50.projRows Stage50.base17 17 Stage50.f17)

def affineLinks : List (Chart × Chart) :=
  links.filter (fun r => common17Charts.contains (tup r.2))

def affine17 : List Stage50.Chart := affineLinks.map (fun r => tup r.1)

def growing17 : List Stage50.Chart :=
  [(5,147026880,24504480,1),(5,147026880,24504480,5),
   (7,147026880,24504480,1),(7,147026880,24504480,5)]

theorem partition17 : Stage50.sameSet rejected17 (affine17 ++ specials ++ growing17)=true := by
  native_decide

theorem partitionCounts17 : affine17.length=272 ∧ specials.length=18 ∧ growing17.length=4 ∧
    rejected17.length=294 ∧ (affine17++specials++growing17).eraseDups.length=294 := by
  native_decide

theorem affineLinksValid : affineLinks.all (fun r => validProjection r.1 r.2)=true := by
  native_decide

theorem rejected17Mem (c : Stage50.Chart) (hc : c ∈ rejected17) :
    c ∈ affine17 ∨ c ∈ specials ∨ c ∈ growing17 := by
  have H := partition17
  unfold Stage50.sameSet at H
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at H
  have hp := List.contains_iff_mem.mp (List.all_eq_true.mp H.1.2 c hc)
  simp only [List.mem_append] at hp
  rcases hp with (h|h)|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem affineNoGood (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hcommon : ∀ q, q∈common17Charts → ¬good q) :
    ∀ c, c∈affine17 → ¬good c := by
  intro c hc hg
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hc
  have hv := List.all_eq_true.mp affineLinksValid r hr
  have htarget := List.contains_iff_mem.mp (List.mem_filter.mp hr).2
  rw [←he] at hg
  exact hcommon _ htarget (hproj _ _ hv hg)

/-- The entire period-17 rejection table follows from the 34 shared
    affine tests, the 18 special-parent tests, and exactly four growing
    cases. All structural compatibility hypotheses remain explicit. -/
theorem projection17Rejects (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hcommon : ∀ q, q∈common17Charts → ¬good q)
    (hspecial : ∀ q, q∈specials → ¬good q)
    (hgrowing : ∀ q, q∈growing17 → ¬good q) :
    Stage50.ProjRejects good Stage50.base17 17 Stage50.f17 := by
  apply fromRejected good _ _ _
  intro c hc
  have hc' : c∈rejected17 := hc
  rcases rejected17Mem c hc' with ha|hs|hg
  · exact affineNoGood good hproj hcommon c ha
  · exact hspecial c hs
  · exact hgrowing c hg

end Stage53
#print axioms Stage53.partition17
#print axioms Stage53.partitionCounts17
#print axioms Stage53.affineLinksValid
#print axioms Stage53.rejected17Mem
#print axioms Stage53.affineNoGood
#print axioms Stage53.projection17Rejects
