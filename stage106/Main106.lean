import GapDrop106

/-! The dichotomy for general matches, and the obstruction when no
multiplicity decreases. -/
namespace Stage106
open Stage95 Stage96 Stage98 Stage103 Stage105
set_option maxHeartbeats 1500000

theorem risesSeparate106 {x y i j p q k l : ℕ} (hx : 0<x) (hxy : x<y)
    (hi : i≤2) (hj : j≤2) (hn : i≠j) (hk : 0<k) (hl : 0<l)
    (hp : rise106 x y i p k) (hq : rise106 x y j q l) : p≠q := by
  rintro rfl
  have hh := shared106 hi hj hn hp.1 hp.2.1 hq.2.1
  obtain ⟨rfl,hh⟩ := hh
  have two {a b k : ℕ} (ha : 0<a) (hb : 0<b) (hk : 0<k)
      (hd : 2∣a) (hv : k*a.factorization 2<b.factorization 2) : 4∣b := by
    have := Nat.mul_pos hk (Nat.prime_two.factorization_pos_of_dvd ha.ne' hd)
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mpr
      (by omega : 2≤b.factorization 2)
  have := two (by omega) (by omega) hk hp.2.1 hp.2.2
  have := two (by omega) (by omega) hl hq.2.1 hq.2.2
  omega

def threeRises106 (x y : ℕ) : Prop :=
  ∃ p q r : ℕ, p≠q ∧ p≠r ∧ q≠r ∧ rise106 x y 0 p 4 ∧ rise106 x y 1 q 6 ∧
    rise106 x y 2 r 4 ∧ (rise106 x y 0 p 6 ∨ rise106 x y 2 r 6)

theorem noLoss106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1) :
    threeRises106 x y := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩,i,s,hi,hu⟩ :=
    purePositions106 hx hxy hs ((denominator106 hx hxy).mp hd)
  have h4 : rise106 x y i s 4 := ⟨hu.1,hu.2.1,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 4≤6)) hu.2.2⟩
  have diff {i j p q k l : ℕ} (hp : rise106 x y i p k) (hq : rise106 x y j q l)
      (hi : i≤2) (hj : j≤2) (hn : i≠j) (hk : 0<k) (hl : 0<l) : p≠q :=
    risesSeparate106 hx hxy hi hj hn hk hl hp hq
  rcases hi with rfl|rfl
  · refine ⟨s,q,r,diff h4 hq ?_ ?_ ?_ ?_ ?_,diff h4 hr ?_ ?_ ?_ ?_ ?_,
      diff hq hr ?_ ?_ ?_ ?_ ?_,h4,hq,hr,Or.inl hu⟩ <;> decide
  refine ⟨p,q,s,diff hp hq ?_ ?_ ?_ ?_ ?_,diff hp h4 ?_ ?_ ?_ ?_ ?_,
    diff hq h4 ?_ ?_ ?_ ?_ ?_,hp,hq,h4,Or.inr hu⟩ <;> decide

theorem alternatives106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    (1<tail95 x y 1 ∧ mixed106 x y) ∨ (tail95 x y 1=1 ∧ threeRises106 x y) := by
  have := tailPos95 hx y 1
  by_cases hd : tail95 x y 1=1
  · exact Or.inr ⟨hd,noLoss106 hx hxy hs hd⟩
  have hh : 1<tail95 x y 1 := by omega
  exact Or.inl ⟨hh,(pivot106 hx hxy hs).mp hh⟩

theorem noLossResidue106 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : y-x=m*upperRad95 y)
    (hd : tail95 x y 1=1) : x%8=y%8 ∧ m%4=0 := by
  have ha := (denominator106 hx hxy).mp hd
  have h0 := ha 0 (by decide)
  have h2 := ha 2 (by decide)
  rcases multiplierResidue96 hxy hm hs with h|h|h
  · exact h
  · have := dvd_trans (show 8∣x+0 by omega) h0
    omega
  have := dvd_trans (show 8∣x+2 by omega) h2
  omega

theorem goalIff106 :
    (∀ x y : ℕ, 0<x → x<y → (∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) → mixed106 x y) ↔
    (∀ x y : ℕ, 0<x → x<y → (∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) → ¬monotone106 x y) := by
  constructor
  · intro h x y hx hxy hs
    exact (mixedIff106 hx hxy hs).mp (h x y hx hxy hs)
  intro h x y hx hxy hs
  exact cross106 hx hxy hs (h x y hx hxy hs)
end Stage106
