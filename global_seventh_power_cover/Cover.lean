import Mathlib.Tactic
namespace SeventhCover850

-- Seven-fold truncation dominates the sixth-excess budget.
theorem seventh_block (e : ℕ) : e - 6 ≤ 7 * (e / 7) := by omega

theorem rising_block (e f : ℕ) (hf : 1 ≤ f) :
    e - f - 5 ≤ 7 * (e / 7) := by
  omega

theorem spectral_margin (T H : ℝ) (hT : 100000 ≤ T)
    (hH : (83358 / 100000 : ℝ) * T - 869 ≤ H) :
    (103 / 125 : ℝ) * T < H := by linarith

theorem prefix_composite_bound {a p L : ℕ} (ha : a ≤ L) (hp : p ≤ a) :
    a * p ≤ L * L := by
  exact Nat.mul_le_mul ha (hp.trans ha)

theorem prefix_single_bound {p X n : ℕ} (hn : 0 < n)
    (hd : p^7 ∣ n) (hu : n ≤ 2*X+1) : p^7 ≤ 2*X+1 :=
  (Nat.le_of_dvd hn hd).trans hu

theorem selected_power {p k e : ℕ} (hk : k ≤ e / 7) :
    p^(7*k) ∣ p^e := by
  apply pow_dvd_pow
  omega

theorem shifted_divisibility {q n i : ℤ} (h : q ∣ n+i) :
    q ∣ (n + i) * (n + i) := dvd_mul_of_dvd_left h _

theorem exponent_balance :
    (1:ℚ) - (103/875)*6 = 257/875 ∧
    (2:ℚ)*(103/875) = 206/875 ∧
    (206/875:ℚ) < 257/875 ∧ (1/7:ℚ) < 257/875 := by norm_num

#print axioms seventh_block
#print axioms rising_block
#print axioms spectral_margin
#print axioms prefix_composite_bound
#print axioms prefix_single_bound
#print axioms selected_power
#print axioms shifted_divisibility
#print axioms exponent_balance
end SeventhCover850
