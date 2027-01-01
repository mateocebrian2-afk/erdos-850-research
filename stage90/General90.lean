import Balance90
import Growth90

namespace Stage90
set_option maxHeartbeats 1500000

/-- Only the upper multiplicities are constrained in this implication. -/
theorem far90 {x y : ℕ} (hx : 0 < x)
    (hy : (x+1)^2 ≤ y+1) (hlim : 15147000*(x+1) ≤ y+1) :
    ∃ i : ℕ, i ≤ 2 ∧ ∃ p : ℕ, Nat.Prime p ∧
      5*(x+i).factorization p < (y+i).factorization p := by
  by_contra hn
  have hy0 : 0 < y := by omega
  have H : ∀ i : ℕ, i ≤ 2 → y+i ∣ 1*(x+i)^5 := by
    intro i hi
    rw [one_mul]
    apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
    rw [Nat.factorization_pow]
    intro p
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases h : Nat.Prime p
    · exact le_of_not_gt fun hh => hn ⟨i,hi,p,h,hh⟩
    rw [Nat.factorization_eq_zero_of_not_prime _ h]
    omega
  have hh := growth90 hx hy (by decide : 0 < 1) H
  simp only [one_pow, mul_one] at hh
  exact hlim.not_gt hh

/-- Both height regimes in one implication. The small-start cutoff is
    needed only on the far side. -/
theorem twoRegions90 {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hrange : (y-x)^2 ≤ 5*x*y ∨
      (15147000 ≤ x+1 ∧ (x+1)^2 ≤ y+1)) :
    ∃ i : ℕ, i ≤ 2 ∧ ∃ p : ℕ, Nat.Prime p ∧
      (5*(x+i).factorization p < (y+i).factorization p ∨
       5*(y+i).factorization p < (x+i).factorization p) := by
  rcases hrange with hn|⟨hc,hy⟩
  · exact multiplicityFive90 hx hxy hn
  have hs : 15147000*(x+1) ≤ y+1 :=
    (Nat.mul_le_mul_right _ hc).trans (by rwa [←sq])
  obtain ⟨i,hi,p,hp,h⟩ := far90 hx hy hs
  exact ⟨i,hi,p,hp,Or.inl h⟩


/-- Application directly to the radical-matching question, expressed
    through prime divisibility in the two rows. -/
theorem sixthPower90 {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (H : ∀ i : ℕ, i ≤ 2 → ∀ p : ℕ, Nat.Prime p → (p ∣ x+i ↔ p ∣ y+i))
    (hrange : (y-x)^2 ≤ 5*x*y ∨
      (15147000 ≤ x+1 ∧ (x+1)^2 ≤ y+1)) :
    ∃ i : ℕ, i ≤ 2 ∧ ∃ p : ℕ, Nat.Prime p ∧ (p^6 ∣ x+i ∨ p^6 ∣ y+i) := by
  obtain ⟨i,hi,p,hp,h⟩ := twoRegions90 hx hxy hrange
  have hx0 : x+i ≠ 0 := by omega
  have hy0 : y+i ≠ 0 := by omega
  refine ⟨i,hi,p,hp,?_⟩
  rcases h with hr|hl
  · have hh := (hp.dvd_iff_one_le_factorization hx0).mp
      ((H i hi p hp).mpr ((hp.dvd_iff_one_le_factorization hy0).mpr (by omega)))
    exact Or.inr ((hp.pow_dvd_iff_le_factorization hy0).mpr (by omega))
  · have hh := (hp.dvd_iff_one_le_factorization hy0).mp
      ((H i hi p hp).mp ((hp.dvd_iff_one_le_factorization hx0).mpr (by omega)))
    exact Or.inl ((hp.pow_dvd_iff_le_factorization hx0).mpr (by omega))

end Stage90

#print axioms Stage90.far90
#print axioms Stage90.sixthPower90

