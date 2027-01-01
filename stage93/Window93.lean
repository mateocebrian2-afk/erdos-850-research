import Boundary93
namespace Stage93
open Stage90 Stage91

/-- A strict increase on a narrower height range, without an absolute bound on Y. -/
theorem window93 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hT : (x+1)^15 ≤ (y+1)^7)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      16*(x+i).factorization p < 3*(y+i).factorization p := by
  have hx0 : 0 < x := by omega
  have hY : (x+1)^2 ≤ y+1 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 7≠0)).mp
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (Nat.succ_pos x) (by decide : 2*7≤15)).trans hT
  by_contra hn
  have H (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) :
      3*(y+i).factorization p ≤ 16*(x+i).factorization p := by
    by_contra! h
    have d := Nat.dvd_of_factorization_pos (show (y+i).factorization p ≠ 0 by omega)
    exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr d,h⟩
  have h6 : excess90 x y ≤ 6 := by have := (residual93 hx hxy hY hs H).1; omega
  obtain ⟨he,h⟩ := common91 (x:=x) (hx0.trans hxy)
  have hg := growth91 hx0 hY he h (hs 0 (by decide) 2 Nat.prime_two).mpr
  have hU : y+1 < 1635876000*(x+1) := by
    apply hg.trans_le
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h6 3)).trans (by ring_nf;exact le_rfl)
  have hl : 1635876000^7 ≤ (x+1)^8 := (show (1635876000:ℕ)^7 ≤ (2^27)^8 by decide +kernel).trans
    (Nat.pow_le_pow_left hx 8)
  apply (not_lt_of_ge hT)
  calc
    (y+1)^7 < (1635876000*(x+1))^7 := Nat.pow_lt_pow_left hU (by decide)
    _ ≤ (x+1)^8*(x+1)^7 := by rw [mul_pow];exact Nat.mul_le_mul_right _ hl
    _ = (x+1)^15 := by rw [←pow_add]
end Stage93
#print axioms Stage93.window93
