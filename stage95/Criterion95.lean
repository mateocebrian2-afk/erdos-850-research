import Mathlib.Data.Nat.Log
import Gap95

/-! Exact reformulation of the two support inclusions. -/
namespace Stage95
set_option maxHeartbeats 1200000

private theorem toPower {a δ : ℕ} (ha : 0<a) (hd : 0<δ)
    (hs : ∀ p : ℕ, p.Prime → p∣a → p∣δ) : a ∣ δ^(Nat.log 2 a) := by
  apply (Nat.factorization_le_iff_dvd ha.ne' (by positivity)).mp
  rw [Nat.factorization_pow]
  intro p
  simp only [Finsupp.smul_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases h : p∣a
    · have hpow : p^(a.factorization p) ∣ a := (hp.pow_dvd_iff_le_factorization ha.ne').mpr le_rfl
      have hl := Nat.le_log_of_pow_le (by decide : 1<2)
        ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd ha hpow))
      exact hl.trans (Nat.le_mul_of_pos_right _ (hp.factorization_pos_of_dvd hd.ne' (hs p hp h)))
    rw [Nat.factorization_eq_zero_of_not_dvd h]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

private theorem partSplit (x y : ℕ) : part95 x y 1 * Nat.gcd x y = x := by
  unfold part95
  rw [pow_one]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

/-- D records exactly the lower-to-upper support test when one allows
    arbitrary powers of the gap. Reversing the inputs tests N. -/
theorem oneSide95 {x y δ : ℕ} (hx : 0<x) (hd : 0<δ)
    (he : x+δ=y ∨ y+δ=x) :
    (∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣x+i → p∣y+i) ↔
    tail95 x y 1 ∣ δ^(Nat.log 2 (tail95 x y 1)) := by
  constructor
  · intro hs
    apply toPower (tailPos95 hx _ _) hd
    intro p hp h
    have hP := h.trans (show tail95 x y 1 ∣ block95 x from ⟨_,(splitGap95 x y).symm⟩)
    have each (i : ℕ) (hi : i ≤ 2) (d : p ∣ x+i) : p ∣ δ := by
      have e := hs i hi p hp d
      rcases he with H|H
      · exact (Nat.dvd_add_right d).mp (by rwa [show x+i+δ=y+i by omega])
      exact (Nat.dvd_add_right e).mp (by rwa [show y+i+δ=x+i by omega])
    rcases hp.dvd_mul.mp hP with ht|ht
    · rcases hp.dvd_mul.mp ht with hu|hu
      · exact each 0 (by decide) hu
      exact each 1 (by decide) hu
    exact each 2 (by decide) ht
  intro H i hi p hp d
  have hdv : part95 (x+i) (y+i) 1 ∣ tail95 x y 1 := by
    unfold tail95
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact dvd_mul_left _ _
  have split := d
  rw [←partSplit (x+i) (y+i)] at split
  rcases hp.dvd_mul.mp split with h|h
  · have hδ := hp.dvd_of_dvd_pow (h.trans (hdv.trans H))
    rcases he with e|e
    · rw [show y+i=x+i+δ by omega]
      exact dvd_add d hδ
    exact (Nat.dvd_add_left hδ).mp (by rwa [show y+i+δ=x+i by omega])
  exact h.trans (Nat.gcd_dvd_right _ _)

theorem criterion95 {x y : ℕ} (hx : 0<x) (hxy : x<y) :
    (∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) ↔
    (tail95 x y 1 ∣ (y-x)^(Nat.log 2 (tail95 x y 1)) ∧
     tail95 y x 1 ∣ (y-x)^(Nat.log 2 (tail95 y x 1))) := by
  have h := Nat.sub_pos_of_lt hxy
  rw [←oneSide95 hx h (Or.inl (show x+(y-x)=y by omega)),
      ←oneSide95 (hx.trans hxy) h (Or.inr (show x+(y-x)=y by omega))]
  constructor
  · intro hs
    exact ⟨fun i hi p hp => (hs i hi p hp).mp,fun i hi p hp => (hs i hi p hp).mpr⟩
  rintro ⟨h₁,h₂⟩ i hi p hp
  exact ⟨h₁ i hi p hp, h₂ i hi p hp⟩

end Stage95
