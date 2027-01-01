import Even91
import Nine91
import Power91
import SixTotal91
import Slope91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

/-- At or above the square some prime multiplicity grows by strictly more
    than 26/5. There is no upper bound on the number of primes or on y. -/
theorem slope91 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      26*(x+i).factorization p < 5*(y+i).factorization p := by
  by_contra hn
  have hx0 : 0 < x := by omega
  have H (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) :
      5*(y+i).factorization p ≤ 26*(x+i).factorization p := by
    by_contra! h
    have d := Nat.dvd_of_factorization_pos (show (y+i).factorization p ≠ 0 by omega)
    exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr d,h⟩
  obtain ⟨he,h⟩ := short91 hx hxy hY hs H
  rcases he with e|e|e|e
  · obtain ⟨i,hi,_,hd⟩ := oneSpot91 e (Or.inl rfl) h
    obtain ⟨_,hu⟩ := common91 (x:=x) (hx0.trans hxy)
    rw [e] at hu
    have ho := even91 hx hY rfl hu ((hs 0 (by decide) 2 Nat.prime_two).mpr)
    exact nine91 (hx0.trans hxy) hi (hu i hi) hd ho
  · exact powerFour91 hx hxy hY hs e (oneSpot91 e (Or.inr (Or.inl rfl)) h)
  · exact powerFive91 hx hxy hY hs e (oneSpot91 e (Or.inr (Or.inr rfl)) h)
  · exact sixTotal91 hx hxy hY hs e (fun i hi => (h i hi).2.2)

end Stage91
#print axioms Stage91.slope91
