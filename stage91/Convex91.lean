import Product91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

private theorem lcmProduct {x y : ℕ} :
    excess90 x y ∣ upperPart90 x y * upperPart90 (x+1) (y+1) * upperPart90 (x+2) (y+2) := by
  rw [mul_assoc]
  exact Nat.lcm_dvd (dvd_mul_right _ _)
    (dvd_mul_of_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) _)

private theorem valuationUpper {x y : ℕ} (hx : 0<x) (hy : 0<y) (p : ℕ) :
    (upperPart90 x y).factorization p = y.factorization p - 5*x.factorization p := by
  unfold upperPart90
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hy.ne' (by positivity), Nat.factorization_pow]
  simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
  omega

/-- The chord through the endpoints of the allowed multiplicity interval
    lies above the clipped linear function s ↦ max(0,s−5r). -/
theorem chord91 {a b c d r s : ℕ} (ha : 5*b ≤ a) (hc : d ≤ c)
    (hu : b*s ≤ a*r) (hl : d*r ≤ c*s) :
    (a*c-b*d)*(s-5*r) + ((a-5*b)*d)*r ≤ ((a-5*b)*c)*s := by
  rcases le_or_gt s (5*r) with hh|hh
  · rw [Nat.sub_eq_zero_of_le hh,mul_zero,zero_add,mul_assoc,mul_assoc (a-5*b) c]
    exact Nat.mul_le_mul_left _ hl
  have ht : b*d ≤ a*c := Nat.mul_le_mul (by omega) hc
  have h : (0:ℤ) ≤ (5*(c:ℤ)-d)*(a*r-(b:ℤ)*s) :=
    mul_nonneg (by omega) (sub_nonneg.mpr (by exact_mod_cast hu))
  zify [ha,ht,hh.le]
  linarith only [h]

private theorem localChord {x y a b c d : ℕ} (hx : 0 < x) (hy : 0 < y)
    (ha : 5*b ≤ a) (hc : d ≤ c) (H : ∀ p : ℕ, p.Prime →
      b*y.factorization p ≤ a*x.factorization p ∧ d*x.factorization p ≤ c*y.factorization p) :
    (upperPart90 x y)^(a*c-b*d) * x^((a-5*b)*d) ∣ y^((a-5*b)*c) := by
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
  intro p
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,valuationUpper hx hy]
  by_cases hp : p.Prime
  · exact chord91 ha hc (H p hp).1 (H p hp).2
  rw [Nat.factorization_eq_zero_of_not_prime x hp,Nat.factorization_eq_zero_of_not_prime y hp]
  simp

/-- A rational upper slope a/b and lower slope d/c give a joint upper
    bound. Taking d = 0 leaves the decreases unconstrained. -/
theorem convexDvd91 {x y a b c d : ℕ} (hx : 0 < x) (hxy : x < y)
    (ha : 5*b ≤ a) (hc : d ≤ c)
    (H : ∀ i : ℕ, i ≤ 2 → ∀ p : ℕ, p.Prime →
      b*(y+i).factorization p ≤ a*(x+i).factorization p ∧
      d*(x+i).factorization p ≤ c*(y+i).factorization p) :
    (excess90 x y)^(a*c-b*d) * (x*(x+1)*(x+2))^((a-5*b)*d) ∣
      (y*(y+1)*(y+2))^((a-5*b)*c) := by
  have hy : 0 < y := hx.trans hxy
  have h0 := localChord hx hy ha hc (H 0 (by decide))
  have h1 := localChord (x:=x+1) (y:=y+1) (by omega) (by omega) ha hc (H 1 (by decide))
  have h2 := localChord (x:=x+2) (y:=y+2) (by omega) (by omega) ha hc (H 2 (by decide))
  rw [mul_pow (y*(y+1)),mul_pow y]
  refine dvd_trans (mul_dvd_mul (pow_dvd_pow_of_dvd lcmProduct _) (dvd_refl _)) ?_
  refine dvd_trans (dvd_of_eq ?_) (mul_dvd_mul (mul_dvd_mul h0 h1) h2)
  simp only [mul_pow]
  ring

theorem convexBoth91 {x y a b c d : ℕ} (hx : 0 < x) (hxy : x < y)
    (ha : 5*b ≤ a) (hc : d ≤ c)
    (H : ∀ i : ℕ, i ≤ 2 → ∀ p : ℕ, p.Prime →
      b*(y+i).factorization p ≤ a*(x+i).factorization p ∧
      d*(x+i).factorization p ≤ c*(y+i).factorization p) :
    (excess90 x y)^(a*c-b*d) * (x*(x+1)*(x+2))^((a-5*b)*d) ≤
      (y*(y+1)*(y+2))^((a-5*b)*c) := by
  have hy : 0 < y := hx.trans hxy
  exact Nat.le_of_dvd (by positivity) (convexDvd91 hx hxy ha hc H)

theorem convex91 {x y a b : ℕ} (hx : 0 < x) (hxy : x < y) (ha : 5*b ≤ a)
    (H : ∀ i : ℕ, i ≤ 2 → ∀ p : ℕ, p.Prime →
      b*(y+i).factorization p ≤ a*(x+i).factorization p) :
    (excess90 x y)^a ≤ (y*(y+1)*(y+2))^(a-5*b) := by
  simpa using convexBoth91 hx hxy ha (by decide : 0 ≤ 1) (fun i hi p hp =>
    ⟨H i hi p hp,by simp⟩)


/-- The part of x supported on primes with a strictly positive excess.
    Every such prime occurs with its full multiplicity in x. -/
def upperBase91 (x y : ℕ) : ℕ :=
  (x.factorization.filter (fun p => p ∣ upperPart90 x y)).prod (fun p a => p^a)

private theorem filterPrimes {x y : ℕ} (p : ℕ)
    (hp : p ∈ (x.factorization.filter (fun q => q ∣ upperPart90 x y)).support) :
    p.Prime := by
  rw [Finsupp.support_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

theorem upperBasePos91 (x y : ℕ) : 0 < upperBase91 x y := by
  apply Nat.pos_of_ne_zero
  unfold upperBase91
  rw [Finsupp.prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (filterPrimes p hp).ne_zero

theorem upperBaseVal91 (x y p : ℕ) :
    (upperBase91 x y).factorization p =
      if p ∣ upperPart90 x y then x.factorization p else 0 := by
  unfold upperBase91
  rw [Nat.prod_pow_factorization_eq_self filterPrimes,Finsupp.filter_apply]

private theorem upperBaseBound {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Nat.gcd x y * (upperBase91 x y)^4 * upperPart90 x y ∣ y := by
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  have hu := upperBasePos91 x y
  have hg := Nat.gcd_pos_of_pos_left y hx
  apply (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mp
  rw [Nat.factorization_mul (by positivity) he.ne', Nat.factorization_mul hg.ne'
    (by positivity), Nat.factorization_pow, Nat.factorization_gcd hx.ne' hy.ne']
  intro p
  simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul,
    valuationUpper hx hy,upperBaseVal91]
  by_cases hp : p.Prime
  · split
    · rename_i h
      have hh := hp.factorization_pos_of_dvd he.ne' h
      rw [valuationUpper hx hy] at hh
      omega
    · omega
  rw [Nat.factorization_eq_zero_of_not_prime x hp,Nat.factorization_eq_zero_of_not_prime y hp]
  simp

/-- All three positions, without any bound on the changes in multiplicity.
    For matches every prime of the excess is included in the rising bases. -/
theorem weightedDvd91 {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    (Nat.gcd x y * Nat.gcd (x+1) (y+1) * Nat.gcd (x+2) (y+2)) *
      (upperBase91 x y * upperBase91 (x+1) (y+1) * upperBase91 (x+2) (y+2))^4 *
      excess90 x y ∣ y*(y+1)*(y+2) := by
  have hy : 0 < y := hx.trans hxy
  have h0 := upperBaseBound hx hy
  have h1 := upperBaseBound (x:=x+1) (y:=y+1) (by omega) (by omega)
  have h2 := upperBaseBound (x:=x+2) (y:=y+2) (by omega) (by omega)
  refine dvd_trans (mul_dvd_mul (dvd_refl _) lcmProduct) ?_
  refine dvd_trans (dvd_of_eq ?_) (mul_dvd_mul (mul_dvd_mul h0 h1) h2)
  ring

theorem weighted91 {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    (Nat.gcd x y * Nat.gcd (x+1) (y+1) * Nat.gcd (x+2) (y+2)) *
      (upperBase91 x y * upperBase91 (x+1) (y+1) * upperBase91 (x+2) (y+2))^4 *
      excess90 x y ≤ y*(y+1)*(y+2) := by
  have hy : 0 < y := hx.trans hxy
  exact Nat.le_of_dvd (by positivity) (weightedDvd91 hx hxy)

end Stage91

#print axioms Stage91.convex91
#print axioms Stage91.convexBoth91
#print axioms Stage91.weighted91

