import Denominator106
import Parity105

/-! A gap above three with a genuine drop. Repetition of the prime is
possible in the conclusion only when both endpoints lose multiplicity,
the center loses none and the starts have opposite residues 0 and 6. -/
namespace Stage106
open Stage95 Stage96 Stage98 Stage103 Stage104 Stage105
set_option maxHeartbeats 1600000

def exceptional106 (x y : ℕ) : Prop :=
  (¬x∣y) ∧ (¬x+2∣y+2) ∧ x+1∣y+1 ∧
  ((x%8=0 ∧ y%8=6) ∨ (x%8=6 ∧ y%8=0))

def wideDrop106 (x y : ℕ) : Prop :=
  ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p.Prime ∧ p∣x+i ∧ drop106 x y j q ∧
    (3*(x+j).factorization q+(y+j).factorization q)*(x+i).factorization p <
      (y+i).factorization p*(x+j).factorization q ∧
    (p≠q ∨ (p=2 ∧ q=2 ∧ exceptional106 x y))

private theorem extend106 {x y i j p : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ k : ℕ, k≤2 → same98 (x+k) (y+k))
    (hi : i≤2) (hj : j≤2) (hn : i≠j) (hp : rise106 x y i p 4)
    (hd : ¬x+j∣y+j)
    (hb : i=1 ∨ j=1 ∨ ((¬x∣y) ∧ (¬x+2∣y+2) ∧ x+1∣y+1)) :
    wideDrop106 x y := by
  obtain ⟨q,hq⟩ := down106 hx hxy hd
  have ha := hp.1.factorization_pos_of_dvd (by omega : x+i≠0) hp.2.1
  have hv := hq.2.2
  have hw : (3*(x+j).factorization q+(y+j).factorization q)*(x+i).factorization p <
      (y+i).factorization p*(x+j).factorization q := by
    calc
      _ < 4*(x+j).factorization q*(x+i).factorization p :=
        Nat.mul_lt_mul_of_pos_right (by omega) ha
      _ = 4*(x+i).factorization p*(x+j).factorization q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hp.2.2.le
  refine ⟨i,j,p,q,hi,hj,hn,hp.1,hp.2.1,hq,hw,?_⟩
  by_cases he : p=q
  swap
  · exact Or.inl he
  subst q
  have h := shared106 hi hj hn hp.1 hp.2.1 hq.2.1
  have h' := hb.resolve_left (by omega) |>.resolve_left (by omega)
  rcases h with ⟨rfl,h⟩
  refine Or.inr ⟨rfl,rfl,h'.1,h'.2.1,h'.2.2,?_⟩
  have h1 := (samePrime104 hx hxy hs hi hj Nat.prime_two hp.2.1 hq.2.1 hw).2.2.1
  have ha4 : 4∣x+j := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : x+j≠0)).mpr
    (by omega : 2≤(x+j).factorization 2)
  have hb4 : ¬4∣y+j := by
    intro ht
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : y+j≠0)).mp
      (show 2^2∣y+j from ht)
    omega
  have hr := residues96 hs
  omega

private theorem centerLoss106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hc : ¬x+1∣y+1)
    {i p : ℕ} (hi : i≤2) (hp : rise106 x y i p 4) : wideDrop106 x y := by
  by_cases h : i=1
  swap
  · exact extend106 hx hxy hs hi (by decide : 1≤2) h hp hc (by simp)
  subst i
  by_cases h0 : x∣y
  swap
  · exact extend106 hx hxy hs hi (by decide : 0≤2) (by decide) hp h0 (by simp)
  by_cases h2 : x+2∣y+2
  swap
  · exact extend106 hx hxy hs hi (by decide : 2≤2) (by decide) hp h2 (by simp)
  rcases endpointFour106 hx hxy hs h0 h2 with ht|ht
  · obtain ⟨r,hr⟩ := up106 (i:=0) hx hxy hs (by decide) ht
    exact extend106 hx hxy hs (by decide : 0≤2) (by decide : 1≤2) (by decide) hr hc (by simp)
  obtain ⟨r,hr⟩ := up106 (i:=2) hx hxy hs (by decide) ht
  exact extend106 hx hxy hs (by decide : 2≤2) (by decide : 1≤2) (by decide) hr hc (by simp)

theorem largeGap106 {x y i p : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ k : ℕ, k≤2 → same98 (x+k) (y+k)) (hd : ¬monotone106 x y)
    (hi : i≤2) (hp : rise106 x y i p 4) : wideDrop106 x y := by
  by_cases hc : x+1∣y+1
  swap
  · exact centerLoss106 hx hxy hs hc hi hp
  by_cases hm : y+1∣(x+1)^4
  · have h0 : ¬x∣y := fun h => endpointCenterFour105 hx hxy hs (Or.inl rfl) h hc hm
    have h2 : ¬x+2∣y+2 := fun h => endpointCenterFour105 hx hxy hs (Or.inr rfl) h hc hm
    have hh := And.intro h0 (And.intro h2 hc)
    by_cases h : i=0
    · exact extend106 hx hxy hs hi (by decide : 2≤2) (by omega) hp h2 (Or.inr (Or.inr hh))
    exact extend106 hx hxy hs hi (by decide : 0≤2) h hp h0 (Or.inr (Or.inr hh))
  obtain ⟨r,hr⟩ := up106 (i:=1) hx hxy hs (by decide) hm
  by_cases h0 : x∣y
  swap
  · exact extend106 hx hxy hs (by decide : 1≤2) (by decide : 0≤2) (by decide) hr h0 (by simp)
  have h2 : ¬x+2∣y+2 := by
    intro h
    apply hd
    intro j hj
    interval_cases j
    · exact h0
    · exact hc
    exact h
  exact extend106 hx hxy hs (by decide : 1≤2) (by decide : 2≤2) (by decide) hr h2 (by simp)

theorem gapDrop106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ k : ℕ, k≤2 → same98 (x+k) (y+k)) (hd : 1<tail95 x y 1) :
    wideDrop106 x y := by
  obtain ⟨i,j,p,q,hi,hj,hij,hp,hq,ha,hb,hpq,hw⟩ := twoSites105 hx hxy hs
  by_cases h : (y+j).factorization q < (x+j).factorization q
  · exact ⟨i,j,p,q,hi,hj,hij,hp,ha,⟨hq,hb,h⟩,hw,Or.inl hpq⟩
  have ht : 4*(x+i).factorization p < (y+i).factorization p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=(x+j).factorization q)
    rw [mul_right_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hw
  have hn := (mixedIff106 hx hxy hs).mp ((pivot106 hx hxy hs).mp hd)
  exact largeGap106 hx hxy hs hn hi ⟨hp,ha,ht⟩

end Stage106
