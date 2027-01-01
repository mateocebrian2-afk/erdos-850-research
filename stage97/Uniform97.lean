import Target97

/-! A rejection test determined by the upper block alone, prior to choosing m. -/
namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1500000

/-- Location of the multiple forced by a single position of odd-prime changes. -/
def location97 (y k : ℕ) : Prop :=
  (k=1 ∧ (30∣y ∨ 30∣y+2)) ∨
  (k≠1 ∧ (120∣y+1 ∨ (k=0 ∧ 24∣y+2) ∨ (k=2 ∧ 24∣y)))

theorem locationOfSpot97 {y m t k : ℕ} (hk : k≤2) (h : oneSpot97 y m t k) :
    location97 y k := by
  obtain ⟨_,i,hi,hne,ht⟩ := h
  unfold location97
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega

/-- In the absence of the specified multiples, or if t has a prime
outside the two split classes, two positions must have odd changes at
odd primes, one of them at least 11. -/
theorem spreadOdd97 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (h : (∀ k : ℕ, k≤2 → ¬location97 y k) ∨ ¬splitPrimes97 (reducedStep96 x y m)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p.Prime ∧ q.Prime ∧ 11≤p ∧ q≠2 ∧ p≠q ∧
      ((x+i)*(y+i)).factorization p%2=1 ∧ ((x+j)*(y+j)).factorization q%2=1 := by
  obtain ⟨i,p,hi,hp,h11,ho⟩ := localOdd96 hx hxy (fun i hi p hp => (hs i hi p hp).mpr)
    (fun i hi p hp _ => hs i hi p hp)
  by_cases hn : ∀ j : ℕ, j≤2 → j≠i → ¬oddChange97 x y j
  · have hh := oneSpotNecessary97 hx hxy hm hs hi hn
    exact (h.elim (fun h => h i hi (locationOfSpot97 hi hh)) (fun h => h hh.1)).elim
  push_neg at hn
  obtain ⟨j,hj,hji,q,hq,h2,hv⟩ := hn
  refine ⟨i,j,p,q,hi,hj,hji.symm,hp,hq,h11,h2,?_,ho,hv⟩
  rintro rfl
  have hd {l : ℕ} (hl : l≤2) (hv : ((x+l)*(y+l)).factorization p%2=1) : p∣y+l :=
    (hp.dvd_mul.mp (Nat.dvd_of_factorization_pos (by omega :
      ((x+l)*(y+l)).factorization p ≠ 0))).elim (hs l hl p hp).mp id
  rcases lt_or_gt_of_ne hji with hlt|hlt
  · have := Nat.le_of_dvd (by omega : 0<y+i-(y+j)) (Nat.dvd_sub (hd hi ho) (hd hj hv))
    omega
  have := Nat.le_of_dvd (by omega : 0<y+j-(y+i)) (Nat.dvd_sub (hd hj hv) (hd hi ho))
  omega

def upperOdd97 (F b t p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ ∃ k : ℕ, k%2=1 ∧ survives97 F b t p k

/-- All data for this test come from y, F and the number of local rounds. -/
def upperTest97 (y F t : ℕ) : Prop :=
  F<y ∧ (∀ i : ℕ, i≤2 → possibleRise97 F (y+i) t) ∧
  ∃ i p : ℕ, i≤2 ∧ 11≤p ∧ upperOdd97 F (y+i) t p ∧
    (location97 y i ∨ ∃ j r : ℕ, j≤2 ∧ j≠i ∧ r≠p ∧ upperOdd97 F (y+j) t r)

theorem uniformEscape97 {y F t : ℕ}
    (cert : Forced97 y (upperRad95 y) 2 F) (reject : ¬upperTest97 y F t)
    {x m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y := by
  rcases target97 hx hxy hm cert t with h|⟨_,hl,hr,i,p,hi,h11,hp,h⟩
  · exact h
  have weaken {i p : ℕ} (u : possibleOdd97 x y m F t i p) : upperOdd97 F (y+i) t p :=
    ⟨u.1,u.2.1,u.2.2.2.2.2⟩
  exfalso
  apply reject
  refine ⟨hl,hr,i,p,hi,h11,weaken hp,?_⟩
  rcases h with hs|⟨j,r,hj,hji,hrp,hq⟩
  · exact Or.inl (locationOfSpot97 hi hs)
  exact Or.inr ⟨j,r,hj,hji,hrp,weaken hq⟩

end Stage97
