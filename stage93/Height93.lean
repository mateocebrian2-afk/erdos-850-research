import Local93
import Cap93
namespace Stage93

/-- All slopes at most 16/3 imply an absolute upper height bound. -/
theorem height93 {x y : ℕ} (hx : 2^27 ≤ x+1) (hy : (x+1)^2 ≤ y+1)
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      3*(y+i).factorization p ≤ 16*(x+i).factorization p) :
    y+1 < 2^160 := by
  have ha : 0 < x := by omega
  have hb : 0 < y := by nlinarith
  exact cap93 hx hy (local93 ha hb H)

/-- Above the absolute threshold equality at 16/3 is also excluded.
    This result does not use native decision procedures. -/
theorem large93 {x y : ℕ} (hx : 2^27 ≤ x+1) (hy : (x+1)^2 ≤ y+1)
    (ht : 2^160 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      16*(x+i).factorization p < 3*(y+i).factorization p := by
  by_contra hn
  apply (not_lt_of_ge ht)
  apply height93 hx hy
  intro i hi p hp
  by_contra! h
  have d := Nat.dvd_of_factorization_pos (show (y+i).factorization p ≠ 0 by omega)
  exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr d,h⟩

end Stage93
#print axioms Stage93.height93
#print axioms Stage93.large93
