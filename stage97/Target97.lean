import Force97
import SplitGap97
import JacobiLoss97
import ScaleRecover97

/-! Join the local tests and the restrictions across all three slots. -/
namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1800000

def possibleOdd97 (x y m F t i p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ active97 (x+i) (y+i) p ∧ ¬p∣reducedStep96 x y m ∧
  ¬separated97 (x+i) (y+i) p ∧
  ∃ k : ℕ, k%2=1 ∧ survives97 F (y+i) t p k

theorem oddSurvives97 {x y m F i p : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hf : F∣y-x) (t : ℕ)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hi : i≤2) (hp : p.Prime) (hp2 : p≠2)
    (ho : ((x+i)*(y+i)).factorization p%2=1) :
    possibleOdd97 x y m F t i p := by
  have ha : 0<x+i := by omega
  have hb : 0<y+i := by omega
  have hab : x+i<y+i := by omega
  have hu : ∀ r : ℕ, r.Prime → r∣x+i → r∣y+i := fun r hr => (hs i hi r hr).mp
  have h := ho
  rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply] at h
  have hj : jump97 (x+i) (y+i) p%2=1 := by unfold jump97; omega
  refine ⟨hp,hp2,activeOfOdd97 ha hab hu hp ho,?_,?_,_,hj,
    survivesJump97 ha hab (by rwa [show y+i-(x+i)=y-x by omega]) hu t p hp (by omega)⟩
  · intro ht
    have := frozen97 hx hxy hm hp ht hi
    omega
  · intro hsep
    have := evenChange97 ha hab hu hp hsep
    omega

/-- This predicate can be tested using the upper entry and the forced divisor alone. -/
def possibleRise97 (F b t : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 0<k ∧ p^k∣top97 F b ∧ survives97 F b t p k

theorem riseSurvives97 {a b F : ℕ} (ha : 0<a) (hab : a<b) (hf : F∣b-a)
    (hs : ∀ p : ℕ, p.Prime → p∣a → p∣b) (t : ℕ) : possibleRise97 F b t := by
  have hn : ¬b∣a := fun h => (Nat.le_of_dvd ha h).not_gt hab
  rw [←Nat.factorization_prime_le_iff_dvd (ha.trans hab).ne' ha.ne'] at hn
  push_neg at hn
  obtain ⟨p,hp,hu⟩ := hn
  have hj : 0<jump97 a b p := by unfold jump97; omega
  exact ⟨p,_,hp,hj,riseMove97 ha hab hf hp hu,survivesJump97 ha hab hf hs t p hp hj⟩

/-- The large odd change cannot be confined to a single position unless
the multiplier and the upper block pass the splitting and residue tests. -/
def remaining97 (x y m F t : ℕ) : Prop :=
  F∣y-x ∧ F<y ∧ (∀ i : ℕ, i≤2 → possibleRise97 F (y+i) t) ∧
    ∃ i p : ℕ, i≤2 ∧ 11≤p ∧ possibleOdd97 x y m F t i p ∧
      (oneSpot97 y m (reducedStep96 x y m) i ∨
       ∃ j r : ℕ, j≤2 ∧ j≠i ∧ r≠p ∧ possibleOdd97 x y m F t j r)

theorem target97 {x y m F : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (cert : Forced97 y (upperRad95 y) 2 F) (t : ℕ) :
    (∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y) ∨ remaining97 x y m F t := by
  have hr : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  rw [←hm]
  by_cases hn : ∃ p : ℕ, Escape96 x y p
  · exact Or.inl hn
  have hs := matchOfNoEscape96 hxy hr hn
  have hf := forcedDvd97 hx hxy hr (fun i hi p hp => (hs i hi p hp).mp) cert
  have hL := Nat.le_of_dvd (by omega : 0<y-x) hf
  obtain ⟨i,p,hi,hp,h11,ho⟩ := localOdd96 hx hxy ((upperInclusion95 hxy).mpr hr)
    (fun j hj r hq _ => hs j hj r hq)
  refine Or.inr ⟨hf,by omega,?_,i,p,hi,h11,oddSurvives97 hx hxy hm hf t hs hi hp (by omega) ho,?_⟩
  · intro j hj
    exact riseSurvives97 (by omega : 0<x+j) (by omega : x+j<y+j)
      (by rwa [show y+j-(x+j)=y-x by omega]) (fun r hr' => (hs j hj r hr').mp) t
  by_cases h : ∀ j : ℕ, j≤2 → j≠i → ¬oddChange97 x y j
  · exact Or.inl (oneSpotNecessary97 hx hxy hm hs hi h)
  push_neg at h
  obtain ⟨j,hj,hji,r,hq,hq2,hrj⟩ := h
  have hh := oddSurvives97 hx hxy hm hf t hs hj hq hq2 hrj
  refine Or.inr ⟨j,r,hj,hji,?_,hh⟩
  rintro rfl
  have h1 := (oddSurvives97 hx hxy hm hf t hs hi hp (by omega) ho).2.2.1.2.1
  have h2 := hh.2.2.1.2.1
  rcases lt_or_gt_of_ne hji with hlt|hlt
  · have := Nat.le_of_dvd (by omega : 0<y+i-(y+j)) (Nat.dvd_sub h1 h2)
    omega
  have := Nat.le_of_dvd (by omega : 0<y+j-(y+i)) (Nat.dvd_sub h2 h1)
  omega

end Stage97
