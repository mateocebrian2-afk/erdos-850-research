import Strict92
import ReachTable92
import Reach92

namespace Stage92

/-- A uniform strict increase above 100/19 for matches at or above the square. -/
theorem rise92 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      100*(x+i).factorization p < 19*(y+i).factorization p :=
  bridge92 (reachSound92 reachCheck92) hx hxy hY hs (strict92 hx hxy hY hs)

end Stage92
#print axioms Stage92.rise92
