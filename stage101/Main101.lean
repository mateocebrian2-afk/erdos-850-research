import Forced101
import Unit100
import Count101

/-! Any matched triples have multiplicative rank six, modulo two
explicit classical theorems from Stage 100. -/
namespace Stage101
open Stage95 Stage96 Stage98 Stage99 Stage100
set_option maxHeartbeats 2400000

theorem noRelation101 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hst : stormerOdd100) (hlm : lmn100) : ¬ relation99 x y := by
  intro hr
  obtain ⟨m,hm⟩ := (upperInclusion95 hxy).mp (fun i hi p hp => (hs i hi p hp).mpr)
  have heq : y-x=m*upperRad95 y := hm.trans (mul_comm _ _)
  obtain ⟨X,Y,A,B,a,b,c,d,u,v,_,hA,hB,hA4,hB4,hab,_,_,hc,hd,hu,hv,oa,ob,_,hcd,_,
    _,_,_,_,he,hf,_,_,_,_,_,hg,_⟩ := reducedFive99 hx hxy heq hs hr
  have ha := forcedUnit101 hA hB hA4 hB4 hab oa ob hc hd hu hv hcd he hf
  have := (unitIndices100 hA hB hA4 hB4 hab oa ob hc hd hu hv hcd he hf hg).2 hst hlm
  omega

theorem rankSix101 {x y a b c d e f a' b' c' d' e' f' : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hst : stormerOdd100) (hlm : lmn100)
    (h : sixProduct98 x y a b c d e f = sixProduct98 x y a' b' c' d' e' f') :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' ∧ e=e' ∧ f=f' := by
  by_contra hn
  exact noRelation101 hx hxy hs hst hlm ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,hn⟩

theorem escape101 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hr : relation99 x y)
    (hst : stormerOdd100) (hlm : lmn100) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y := by
  rw [←hm]
  by_contra ht
  have hd : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  exact noRelation101 hx hxy (matchOfNoEscape96 hxy hd ht) hst hlm hr

theorem oddIndependence101 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hst : stormerOdd100) (hlm : lmn100) :
    ¬ proportional99 x y ∨ ¬ proportional99 (x+2) (y+2) := by
  by_cases h : proportional99 x y
  · exact Or.inr fun h' => noRelation101 hx hxy hs hst hlm ((rankIff99 hx hxy hs).mpr ⟨h,h'⟩)
  exact Or.inl h

theorem support101 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hst : stormerOdd100) (hlm : lmn100) :
    6 ≤ (x*(x+1)*(x+2)).primeFactors.card := by
  exact sixPrimes101 hx hxy hs (noRelation101 hx hxy hs hst hlm)

end Stage101
