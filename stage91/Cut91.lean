import Cross91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

/-- Above the square the common multiplier alone bounds the upper triple. -/
theorem squareGrowth91 {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hY : (x+1)^2 ≤ y+1) : y+1 < 15147000^2 * (excess90 x y)^6 := by
  obtain ⟨he,hd⟩ := common91 (x:=x) (hx.trans hxy)
  have hl := growth90 hx hY he hd
  apply Nat.lt_of_mul_lt_mul_left (a:=y+1)
  calc
    (y+1)*(y+1) = (y+1)^2 := by rw [pow_two]
    _ < (15147000*(x+1)*(excess90 x y)^3)^2 :=
      Nat.pow_lt_pow_left hl (by decide)
    _ = (x+1)^2 * (15147000^2 * (excess90 x y)^6) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hY

private theorem localCut91 {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (H : ∀ p : ℕ, p.Prime → 6*y.factorization p ≤ 31*x.factorization p) :
    (upperPart90 x y)^31 ∣ y := by
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  apply (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mp
  unfold upperPart90
  rw [Nat.factorization_pow, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hy.ne' (by positivity), Nat.factorization_pow]
  intro p
  simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · have h := H p hp
    omega
  rw [Nat.factorization_eq_zero_of_not_prime y hp]
  simp

/-- At slope 31/6 every local excess has its 31st power in the upper
    entry. The height bound and the convex inequality force it below 13. -/
theorem cut91 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hY : (x+1)^2 ≤ y+1)
    (H : ∀ i : ℕ, i ≤ 2 → ∀ p : ℕ, p.Prime →
      6*(y+i).factorization p ≤ 31*(x+i).factorization p) :
    y+1 < 15147000^2 * (excess90 x y)^6 ∧
    ∀ i : ℕ, i≤2 → upperPart90 (x+i) (y+i) ≤ 12 ∧ (upperPart90 (x+i) (y+i))^31 ∣ y+i := by
  have hl := squareGrowth91 hx hxy hY
  refine ⟨hl,?_⟩
  have hu : (excess90 x y)^31 ≤ y*(y+1)*(y+2) := by
    simpa only [show 31-5*6=1 by decide, pow_one] using convex91 hx hxy (by decide) H
  have hb : (excess90 x y)^13 < 15147000^6 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=(excess90 x y)^18)
    calc
      (excess90 x y)^18 * (excess90 x y)^13 = (excess90 x y)^31 := by rw [←pow_add]
      _ ≤ y*(y+1)*(y+2) := hu
      _ ≤ (y+1)^3 := by nlinarith
      _ < (15147000^2 * (excess90 x y)^6)^3 := Nat.pow_lt_pow_left hl (by decide)
      _ = _ := by ring
  have he : excess90 x y ≤ 2060 := by
    by_contra! h
    exact hb.not_ge ((by decide : (15147000:ℕ)^6 ≤ 2061^13).trans
      (Nat.pow_le_pow_left (show 2061 ≤ excess90 x y by omega) _))
  intro i hi
  have hy : 0 < y+i := by omega
  have hd := localCut91 (by omega : 0 < x+i) hy (H i hi)
  refine ⟨?_,hd⟩
  have ht : (upperPart90 (x+i) (y+i))^31 < 13^31 := calc
    _ ≤ y+i := Nat.le_of_dvd hy hd
    _ ≤ 15147000^2 * (excess90 x y)^6 := by omega
    _ ≤ 15147000^2 * 2060^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
    _ < _ := by decide
  by_contra! h
  exact ht.not_ge (Nat.pow_le_pow_left (show 13 ≤ upperPart90 (x+i) (y+i) by omega) _)

end Stage91
#print axioms Stage91.squareGrowth91
#print axioms Stage91.cut91
