import Cert92
import Table92
import Six92
import Solo92

namespace Stage92
open Stage90 Stage91
set_option maxHeartbeats 1500000

/-- At height at least the square a strict rise above 21/4 is necessary.
    A rise of exactly 21/4 at a different prime is still allowed. -/
theorem strict92 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      21*(x+i).factorization p < 4*(y+i).factorization p := by
  by_contra hn
  have H (i : ℕ) (hi : i ≤ 2) (p : ℕ) (hp : p.Prime) :
      4*(y+i).factorization p ≤ 21*(x+i).factorization p := by
    by_contra! h
    have d := Nat.dvd_of_factorization_pos (show (y+i).factorization p ≠ 0 by omega)
    exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr d,h⟩
  have hne : excess90 x y ≠ 6 :=
    fun h => sixTotal92 hx hxy hY hs h (excessPow92 (by omega) hxy H)
  obtain ⟨i,hi,hu,hd,hr⟩ := reduce92 (sound92 table92) hne hx hxy hY hs H
  exact solo92 hx hxy hY hs rfl hr ⟨i,hi,hu,hd⟩

end Stage92
#print axioms Stage92.strict92
