import Cut91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

private theorem localWideCut91 {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (H : ∀ p : ℕ, p.Prime → 5*y.factorization p ≤ 26*x.factorization p) :
    (upperPart90 x y)^26 ∣ y := by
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

/-- At slope 26/5 every local excess has its 26th power in the upper
    entry. The height bound and the convex inequality force it below 63. -/
theorem wideCut91 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hY : (x+1)^2 ≤ y+1)
    (H : ∀ i : ℕ, i ≤ 2 → ∀ p : ℕ, p.Prime →
      5*(y+i).factorization p ≤ 26*(x+i).factorization p) :
    y+1 < 15147000^2 * (excess90 x y)^6 ∧
    ∀ i : ℕ, i≤2 → upperPart90 (x+i) (y+i) ≤ 62 ∧ (upperPart90 (x+i) (y+i))^26 ∣ y+i := by
  have hl := squareGrowth91 hx hxy hY
  refine ⟨hl,?_⟩
  have hu : (excess90 x y)^26 ≤ y*(y+1)*(y+2) := by
    simpa only [show 26-5*5=1 by decide, pow_one] using convex91 hx hxy (by decide) H
  have hb : (excess90 x y)^8 < 15147000^6 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=(excess90 x y)^18)
    calc
      (excess90 x y)^18 * (excess90 x y)^8 = (excess90 x y)^26 := by rw [←pow_add]
      _ ≤ y*(y+1)*(y+2) := hu
      _ ≤ (y+1)^3 := by nlinarith
      _ < (15147000^2 * (excess90 x y)^6)^3 := Nat.pow_lt_pow_left hl (by decide)
      _ = _ := by ring
  have he : excess90 x y ≤ 242797 := by
    by_contra! h
    exact hb.not_ge ((by decide : (15147000:ℕ)^6 ≤ 242798^8).trans
      (Nat.pow_le_pow_left (show 242798 ≤ excess90 x y by omega) _))
  intro i hi
  have hy : 0 < y+i := by omega
  have hd := localWideCut91 (by omega : 0 < x+i) hy (H i hi)
  refine ⟨?_,hd⟩
  have ht : (upperPart90 (x+i) (y+i))^26 < 63^26 := calc
    _ ≤ y+i := Nat.le_of_dvd hy hd
    _ ≤ 15147000^2 * (excess90 x y)^6 := by omega
    _ ≤ 15147000^2 * 242797^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
    _ < _ := by decide
  by_contra! h
  exact ht.not_ge (Nat.pow_le_pow_left (show 63 ≤ upperPart90 (x+i) (y+i) by omega) _)

/-- A strict slope below 26/5 leaves at least five additional copies of
    every prime dividing the local excess. -/
theorem thick91 {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hs : ∀ p : ℕ, p.Prime → (p∣x ↔ p∣y))
    (H : ∀ p : ℕ, p.Prime → p∣y → 5*y.factorization p < 26*x.factorization p)
    (p : ℕ) (hp : p.Prime) (hd : p∣upperPart90 x y) :
    (upperPart90 x y)^26 * p^5 ∣ y := by
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  have hdiv := localWideCut91 hx hy (fun q hq => by
    by_cases h : q ∣ x
    · exact (H q hq ((hs q hq).mp h)).le
    rw [Nat.factorization_eq_zero_of_not_dvd (mt (hs q hq).mpr h)]
    simp)
  have hp0 := hp.pos
  apply (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mp
  rw [Nat.factorization_mul (by positivity) (by positivity),hp.factorization_pow]
  intro q
  rw [Finsupp.add_apply]
  by_cases heq : q = p
  · subst q
    have hr := H p hp (hd.trans (upperDvd91 x y))
    have hv := hp.factorization_pos_of_dvd he.ne' hd
    rw [Finsupp.single_eq_same,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    unfold upperPart90 at hv ⊢
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hy.ne' (by positivity), Nat.factorization_pow] at hv ⊢
    simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul] at hv ⊢
    omega
  rw [Finsupp.single_eq_of_ne heq, add_zero]
  exact (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mpr hdiv q

end Stage91
#print axioms Stage91.wideCut91
#print axioms Stage91.thick91
