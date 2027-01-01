import JoinPair95
import PairConsequence95
import PairJ95
import PairSize95

/-! No restriction on the relative sizes of the two triples. -/
namespace Stage95
set_option maxHeartbeats 1500000

private theorem impossible {a b h L : ℕ} (hL : 1 ≤ L) (ha : 2^27*L^8 ≤ a)
    (hb : 2048*L^2*a < b) (hh : h=1 ∨ h=2)
    (he : L = charge95 a b * charge95 (a+h) (b+h)) : False := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b := Nat.zero_lt_of_lt hb
  rcases lt_or_ge (b^2) (256*L*a^3) with hu|hu
  · obtain ⟨hf,hs⟩ := sizeScaled95 hL ha hb hu hh
    exact (not_lt_of_ge (joinF95 ha0 hb0 hh he hf)) hs
  · have d : b ∣ L*a^3 := by
      apply partDiv95
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have e : b+h ∣ L*(a+h)^3 := by
      apply partDiv95
      rw [he]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    obtain ⟨hf,hs⟩ := sizeJ95 hL ha hb hu hh d e
    exact (not_lt_of_ge (joinJ95 ha0 hb0 hh he hf)) hs

/-- After any one position is removed, the two remaining positions
    must still pay for a power of x, regardless of the removed entries. -/
theorem pairs95 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    AllPairs95 x y := by
  intro i h hi hh
  by_contra! hle
  let L := charge95 (x+i) (y+i) * charge95 (x+i+h) (y+i+h)
  have hl : 1 ≤ L := Nat.mul_pos (chargePos95 (by omega) (by omega))
    (chargePos95 (by omega) (by omega))
  have hb := scaledGap95 hle hxy hs hi hh rfl
  exact impossible hl (le_trans hle (Nat.le_add_right _ _)) hb hh rfl

theorem triple95 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    x^3 < (2^27)^3 * (tail95 x y 2 * tail95 y x 3)^16 :=
  chargeCube95 (pairs95 hx hxy hs)

theorem spread95 {x y : ℕ} (hx : 2^27 ≤ x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i j p q : ℕ, i ≤ 2 ∧ j ≤ 2 ∧ i ≠ j ∧ p.Prime ∧ q.Prime ∧
      (2*(y+i).factorization p < (x+i).factorization p ∨
       3*(x+i).factorization p < (y+i).factorization p) ∧
      (2*(y+j).factorization q < (x+j).factorization q ∨
       3*(x+j).factorization q < (y+j).factorization q) :=
  twoExtreme95 hx hxy (pairs95 (by omega) hxy hs)

end Stage95
