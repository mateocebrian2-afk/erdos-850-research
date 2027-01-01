import Even94
import FiveRise94
import Six94
import PairRise94
import PairHigh94

namespace Stage94
open Stage90 Stage93

/-- At or above the square one increase is strictly greater than 16/3. -/
theorem strict94 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      16*(x+i).factorization p < 3*(y+i).factorization p := by
  by_contra hn
  have H (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) :
      3*(y+i).factorization p ≤ 16*(x+i).factorization p := by
    by_contra! h
    have d := Nat.dvd_of_factorization_pos (show (y+i).factorization p ≠ 0 by omega)
    exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr d,h⟩
  rcases (residual93 hx hxy hY hs H).1 with h|h|h
  · exact four94 hx hxy hY hs H h
  · exact five94 hx hxy hY hs H h
  exact six94 hx hxy hY hs H h

/-- Two distinct primes at two different sites. The stronger rise
    can be imposed first, since every complementary pair forces another. -/
theorem simultaneous94 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p≠q ∧ p.Prime ∧ q.Prime ∧
      p ∣ x+i ∧ q ∣ x+j ∧ 16*(x+i).factorization p < 3*(y+i).factorization p ∧
      10*(x+j).factorization q < 3*(y+j).factorization q := by
  obtain ⟨i,p,hi,hp,hd,hr⟩ := strict94 hx hxy hY hs
  obtain ⟨j,q,hj,hji,hq,he,ht⟩ := anotherHigh94 (by omega) hxy hY hs i
  refine ⟨i,j,p,q,hi,hj,Ne.symm hji,?_,hp,hq,hd,he,hr,ht⟩
  intro hpq
  subst q
  have ha := hp.factorization_pos_of_dvd (by omega : x+i ≠ 0) hd
  have hb := hp.factorization_pos_of_dvd (by omega : x+j ≠ 0) he
  have u := (hp.pow_dvd_iff_le_factorization (by omega : y+i ≠ 0)).mpr (by omega : 4 ≤ (y+i).factorization p)
  have v := (hp.pow_dvd_iff_le_factorization (by omega : y+j ≠ 0)).mpr (by omega : 4 ≤ (y+j).factorization p)
  have l := Nat.pow_le_pow_left hp.two_le 4
  rcases lt_or_gt_of_ne hji with H|H
  · have := Nat.le_of_dvd (by omega : 0 < y+i-(y+j)) (Nat.dvd_sub u v)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < y+j-(y+i)) (Nat.dvd_sub v u)
    omega


end Stage94
#print axioms Stage94.strict94
#print axioms Stage94.simultaneous94
