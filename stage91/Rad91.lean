import Limit91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

/-- Product of the distinct primes of a. -/
def rad91 (a : ℕ) := ∏ p ∈ a.primeFactors, p

/-- The divisibility modulus at strict slope 21/4. -/
def mod91 (a : ℕ) := a^21 * (rad91 a)^5

theorem radPos91 (a : ℕ) : 0 < rad91 a := by
  apply Nat.pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem radSupport91 {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hd : p ∣ a) :
    p ∣ rad91 a :=
  Finset.dvd_prod_of_mem (fun q : ℕ => q) (Nat.mem_primeFactors.mpr ⟨hp,hd,ha.ne'⟩)

private theorem coprimeProd91 {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hn : p ∉ s) (hs : ∀ q ∈ s, q.Prime) : p.Coprime (∏ q ∈ s, q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq]
    simp only [Finset.mem_insert,not_or] at hn
    exact ((Nat.coprime_primes hp (hs q (Finset.mem_insert_self _ _))).mpr hn.1).mul_right
      (ih hn.2 (fun r hr => hs r (Finset.mem_insert_of_mem hr)))

private theorem merge91 {a y : ℕ} (h0 : a ∣ y) (s : Finset ℕ)
    (H : ∀ p ∈ s, p.Prime ∧ a*p^5 ∣ y) :
    a*(∏ p ∈ s, p)^5 ∣ y := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert p s hp ih =>
    have Hs (q : ℕ) (hq : q ∈ s) := H q (Finset.mem_insert_of_mem hq)
    have h := H p (Finset.mem_insert_self _ _)
    have hc := coprimeProd91 h.1 s hp (fun q hq => (Hs q hq).1)
    rw [Finset.prod_insert hp,mul_pow,←Nat.dvd_div_iff_mul_dvd h0]
    exact (hc.pow 5 5).mul_dvd_of_dvd_of_dvd
      ((Nat.dvd_div_iff_mul_dvd h0).mpr h.2) ((Nat.dvd_div_iff_mul_dvd h0).mpr (ih Hs))

/-- The five extra copies of each prime may be charged simultaneously
    because the residual powers are pairwise coprime. -/
theorem radDvd91 {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hs : ∀ p : ℕ, p.Prime → (p∣x ↔ p∣y))
    (H : ∀ p : ℕ, p.Prime → p∣y → 4*y.factorization p < 21*x.factorization p) :
    mod91 (upperPart90 x y) ∣ y := by
  by_cases h : upperPart90 x y = 1
  · simp [h,mod91,rad91]
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  have h0 : (upperPart90 x y)^21 ∣ y :=
    (dvd_mul_right _ (p^5)).trans (charge21 hx hy hs H p hp hd)
  apply merge91 h0
  intro q hq
  obtain ⟨hq',hd',_⟩ := Nat.mem_primeFactors.mp hq
  exact ⟨hq',charge21 hx hy hs H q hq' hd'⟩

end Stage91
#print axioms Stage91.radPos91
#print axioms Stage91.radSupport91
#print axioms Stage91.radDvd91
