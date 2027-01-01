import Boundary93
import FastTable94
import TrialSound94

namespace Stage94
open Stage90 Stage91 Stage93

/-- At E=5 one site carries all the excess. The factor 5^16 at that
    site reduces the adjacent-entry test to the table with B=125. -/
theorem five94 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      3*(y+i).factorization p ≤ 16*(x+i).factorization p)
    (he : excess90 x y = 5) : False := by
  have hp := excessProduct91 (x:=x) (y:=y) (hs 0 (by decide) 2 Nat.prime_two).mpr
  rw [he] at hp
  have p5 : Nat.Prime 5 := by decide
  have ha : ∃ i : ℕ, i ≤ 2 ∧ 5 ∣ upperPart90 (x+i) (y+i) := by
    rcases p5.dvd_mul.mp (dvd_of_eq hp) with h|h
    · rcases p5.dvd_mul.mp h with h|h
      · exact ⟨0,by decide,h⟩
      exact ⟨1,by decide,h⟩
    exact ⟨2,by decide,h⟩
  obtain ⟨i,hi,hd⟩ := ha
  have hei : upperPart90 (x+i) (y+i) = 5 := by
    refine Nat.dvd_antisymm ?_ hd
    rw [←he]
    unfold excess90
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
    · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
  have he16 := sixteen93 (by omega : 0 < x+i) (by omega : 0 < y+i) (H i hi)
  rw [hei] at he16
  exact eliminate94 tableFive94 hx hxy hY hs he hi hei
    (by decide) (by decide) (by decide) he16

end Stage94
#print axioms Stage94.five94
