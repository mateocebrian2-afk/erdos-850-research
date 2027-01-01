import FinStep95
import SoundStep95

/-! No absolute threshold and no growth condition on the two centers. -/
namespace Stage95
open Stage91
set_option maxHeartbeats 2200000

private theorem allOne {x y : ℕ} (hx : 0<x) (k : ℕ)
    (hc : ∀ i : ℕ, i≤2 → x+i ∣ (y+i)^k) : revProduct95 x y k = 1 := by
  have one (i : ℕ) (hi : i≤2) : revExcess95 (x+i) (y+i) k = 1 := by
    unfold revExcess95
    rw [Nat.gcd_eq_left (hc i hi), Nat.div_self (by omega)]
  unfold revProduct95
  rw [show revExcess95 x y k = 1 from one 0 (by decide),one 1 (by decide),one 2 (by decide)]

private theorem capDvd {a b k : ℕ} (ha : 0<a) (hb : 0<b)
    (h : ∀ p : ℕ, p.Prime → a.factorization p ≤ k*b.factorization p) : a ∣ b^k := by
  apply (Nat.factorization_le_iff_dvd ha.ne' (by positivity)).mp
  rw [Nat.factorization_pow]
  intro p
  simp only [Finsupp.smul_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · exact h p hp
  rw [Nat.factorization_eq_zero_of_not_prime a hp]
  exact Nat.zero_le _

/-- Under the upward cap of five, the downward excess above two is
    nontrivial. The lower entry is large and Y lies below the square. -/
theorem belowFive95 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hc : ∀ i : ℕ, i≤2 → y+i ∣ (x+i)^5) :
    7573500 ≤ x ∧ y+1 < (x+1)^2 ∧ 4 ≤ revProduct95 x y 2 := by
  have hlu : 7573500 ≤ x := by
    by_contra! h
    exact finiteStep95 hx hxy h hs hc checkedStep95
  have hy : y+1 < (x+1)^2 := by
    by_contra! h
    have hu := growth91 hx h (by decide : 0<1)
      (fun i hi => by rw [one_mul]; exact hc i hi) (hs 0 (by decide) 2 Nat.prime_two).mpr
    have hb := Nat.mul_le_mul_right (x+1) (show 7573500 ≤ x+1 by omega)
    rw [pow_two] at h
    omega
  refine ⟨hlu,hy,?_⟩
  have H := reverse95 hx hxy hy.le
  rw [allOne (hx.trans hxy) 5 hc,one_pow,mul_one] at H
  by_contra! h
  have Hu := Nat.pow_le_pow_left (show revProduct95 x y 2 ≤ 3 by omega) 3
  have Hd := Nat.pow_le_pow_left (show y-x ≤ y+1 by omega) 2
  have H' := H.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left _ Hd) Hu)
  rw [mul_right_comm] at H'
  have := Nat.lt_of_mul_lt_mul_right H'
  omega

/-- Every matching triple has an upward jump beyond five, or a
    downward jump beyond two. The thresholds are strict on both sides. -/
theorem either95 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      (5*(x+i).factorization p < (y+i).factorization p ∨
       2*(y+i).factorization p < (x+i).factorization p) := by
  by_contra hn
  have up (i : ℕ) (hi : i≤2) : y+i ∣ (x+i)^5 := by
    apply capDvd (by omega) (by omega)
    intro p hp
    by_contra! h
    have hd := Nat.dvd_of_factorization_pos (show (y+i).factorization p ≠ 0 by omega)
    exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr hd,Or.inl h⟩
  have down (i : ℕ) (hi : i≤2) : x+i ∣ (y+i)^2 := by
    apply capDvd (by omega) (by omega)
    intro p hp
    by_contra! h
    have hd := Nat.dvd_of_factorization_pos (show (x+i).factorization p ≠ 0 by omega)
    exact hn ⟨i,p,hi,hp,hd,Or.inr h⟩
  have h := (belowFive95 hx hxy hs up).2.2
  rw [allOne hx 2 down] at h
  omega

end Stage95
#print axioms Stage95.belowFive95
#print axioms Stage95.either95
