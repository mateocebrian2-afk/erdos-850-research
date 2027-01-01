import One91

namespace Stage93
open Stage90 Stage91
set_option maxHeartbeats 1500000

private theorem val93 {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (p : ℕ) :
    (upperPart90 x y).factorization p = y.factorization p - 5*x.factorization p := by
  unfold upperPart90
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hy.ne' (by positivity),Nat.factorization_pow]
  simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
  omega

/-- A rise strictly between 21/4 and 16/3 contributes a prime square. -/
theorem square93 {x y p : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hp : p.Prime) (hl : 21*x.factorization p < 4*y.factorization p)
    (hu : 3*y.factorization p < 16*x.factorization p) :
    4 ∣ upperPart90 x y ∨ 9 ∣ upperPart90 x y ∨ 25 ≤ upperPart90 x y := by
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  have hd : p^2 ∣ upperPart90 x y := by
    apply (hp.pow_dvd_iff_le_factorization he.ne').mpr
    rw [val93 hx hy]
    omega
  by_cases h : p=2
  · subst p; exact Or.inl hd
  by_cases h' : p=3
  · subst p; exact Or.inr (Or.inl hd)
  have hn : p≠4 := by
    intro hh
    subst p
    exact (by decide : ¬ Nat.Prime 4) hp
  have h5 : 5 ≤ p := by have := hp.two_le; omega
  exact Or.inr (Or.inr ((Nat.pow_le_pow_left h5 2).trans (Nat.le_of_dvd he hd)))

/-- Once there is a single excess containing a prime square, exactly
    four cofactor ranges need examination. -/
theorem four93 {x y e : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : upperPart90 x y = e)
    (hm : y ≤ 7573500^2*e^6)
    (hS : 4∣e ∨ 9∣e ∨ 25≤e)
    (H : ∀ p : ℕ, p.Prime → p∣y → 3*y.factorization p < 16*x.factorization p) :
    (e=4 ∧ 2^37∣y) ∨ (e=8 ∧ 2^53∣y) ∨ (e=9 ∧ 3^37∣y) ∨ (e=16 ∧ 2^69∣y) := by
  have he0 : 0<e := by rw [←he]; exact Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  have v := val93 hx hy
  rw [he] at v
  have h16 : e^16 ∣ y := by
    apply (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mp
    rw [Nat.factorization_pow]
    intro p
    simp only [Finsupp.smul_apply,smul_eq_mul,v]
    by_cases hp : p.Prime
    · by_cases hd : p∣y
      · have := H p hp hd
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hd]; simp
    rw [Nat.factorization_eq_zero_of_not_prime y hp]; simp
  have h23 : e ≤ 23 := by
    by_contra! hh
    have hu := (Nat.le_of_dvd hy h16).trans hm
    have h24 := Nat.pow_le_pow_left (by omega : 24≤e) 10
    apply (not_lt_of_ge hu)
    rw [show e^16 = e^10*e^6 by ring]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) h24) (by positivity)
  have f {p : ℕ} (hp : p.Prime) (n : ℕ) (d : p^(n+1)∣e) : p^(16*(n+1)+5) ∣ y := by
    have hv := (hp.pow_dvd_iff_le_factorization he0.ne').mp d
    rw [v] at hv
    have h := H p hp (Nat.dvd_of_factorization_pos (by omega : y.factorization p ≠ 0))
    exact (hp.pow_dvd_iff_le_factorization hy.ne').mpr (by omega)
  have hs : e=4 ∨ e=8 ∨ e=9 ∨ e=12 ∨ e=16 ∨ e=18 ∨ e=20 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨rfl,f Nat.prime_two 1 (by decide)⟩
  · exact Or.inr (Or.inl ⟨rfl,f Nat.prime_two 2 (by decide)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,f Nat.prime_three 1 (by decide)⟩))
  · have d := (by decide : (2^37:ℕ).Coprime (3^21)).mul_dvd_of_dvd_of_dvd
      (f Nat.prime_two 1 (by decide)) (f Nat.prime_three 0 (by decide))
    exact False.elim ((by decide : ¬ (2:ℕ)^37*3^21 ≤ 7573500^2*12^6)
      ((Nat.le_of_dvd hy d).trans hm))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,f Nat.prime_two 3 (by decide)⟩))
  · have d := (by decide : (2^21:ℕ).Coprime (3^37)).mul_dvd_of_dvd_of_dvd
      (f Nat.prime_two 0 (by decide)) (f Nat.prime_three 1 (by decide))
    exact False.elim ((by decide : ¬ (2:ℕ)^21*3^37 ≤ 7573500^2*18^6)
      ((Nat.le_of_dvd hy d).trans hm))
  · have d := (by decide : (2^37:ℕ).Coprime (5^21)).mul_dvd_of_dvd_of_dvd
      (f Nat.prime_two 1 (by decide)) (f (by decide : Nat.Prime 5) 0 (by decide))
    exact False.elim ((by decide : ¬ (2:ℕ)^37*5^21 ≤ 7573500^2*20^6)
      ((Nat.le_of_dvd hy d).trans hm))

end Stage93
#print axioms Stage93.square93
#print axioms Stage93.four93
