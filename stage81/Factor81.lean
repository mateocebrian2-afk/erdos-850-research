import Pair80

namespace Stage81
open Finset Stage79

/-- The factor of the factorial prime to a step divides every product
    of that length along the progression. After solving one congruence
    the product becomes an ascending factorial up to a power of the step. -/
theorem progression81 (m a D : ℕ) (x : ℤ)
    (hD : 0 < D) (hc : Nat.Coprime a D) (hd : D ∣ m.factorial) :
    (D : ℤ) ∣ ∏ j ∈ range m, (x - (a:ℤ)*j) := by
  obtain ⟨v,w,he⟩ := hc.isCoprime
  let n := ((-v*x) % (D:ℤ)).toNat
  have hn : (n:ℤ) ≡ -v*x [ZMOD (D:ℤ)] := by
    unfold n
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    change (-v*x) % (D:ℤ) % (D:ℤ) = (-v*x) % (D:ℤ)
    rw [Int.emod_emod]
  have hx : -(a:ℤ)*n ≡ x [ZMOD (D:ℤ)] := by
    apply (hn.mul_left (-(a:ℤ))).trans
    apply Int.modEq_iff_dvd.mpr
    refine ⟨w*x, ?_⟩
    linear_combination -x * he
  have prod (l : ℕ) : (∏ j ∈ range l, (-(a:ℤ)*((n:ℤ)+j))) ≡
      (∏ j ∈ range l, (x - (a:ℤ)*j)) [ZMOD (D:ℤ)] := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [prod_range_succ, prod_range_succ, mul_add, neg_mul (a:ℤ) (l:ℤ), ← sub_eq_add_neg]
      exact ih.mul (hx.sub_right _)
  have ha : (D : ℤ) ∣ (n.ascFactorial m : ℤ) := by
    exact_mod_cast hd.trans (Nat.factorial_dvd_ascFactorial n m)
  rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod] at ha
  simp only [Nat.cast_add] at ha
  apply Int.modEq_zero_iff_dvd.mp
  apply (prod m).symm.trans
  rw [prod_mul_distrib]
  exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ha _)

/-- Strip the full power of three and bound the loss by Legendre's formula. -/
theorem factorialPart81 (m : ℕ) : ∃ D : ℕ, 0 < D ∧ Nat.Coprime 3 D ∧
    D ∣ m.factorial ∧ m.factorial ≤ 2^m * D := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let v := padicValNat 3 m.factorial
  let D := m.factorial / 3^v
  have hv : 3^v ∣ m.factorial := pow_padicValNat_dvd
  have he : 3^v * D = m.factorial := Nat.mul_div_cancel' hv
  have hD : 0 < D := by
    have := Nat.factorial_pos m
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at he
    omega
  have hc : Nat.Coprime 3 D := by
    apply (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
    intro h
    apply pow_succ_padicValNat_not_dvd (p:=3) (Nat.factorial_ne_zero m)
    change 3^(v+1) ∣ m.factorial
    rw [pow_succ]
    exact (mul_dvd_mul_left (3^v) h).trans (dvd_of_eq he)
  refine ⟨D,hD,hc,Nat.div_dvd_of_dvd hv,?_⟩
  have hleg : 2 * v ≤ m := by
    have H := sub_one_mul_padicValNat_factorial (p:=3) m
    unfold v
    omega
  calc
    m.factorial = 3^v * D := he.symm
    _ ≤ (2^2)^v * D := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ 2^m * D := by
      rw [←pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hleg)

/-- For either pair of residues, the omitted nodes include a progression
    of m terms. A single divisor works for all interpolation coefficients. -/
theorem common81 (s m : ℕ) (hs : s=1 ∨ s=2) :
    ∃ D : ℕ, 0<D ∧ m.factorial ≤ 2^m*D ∧ ∀ i : ℕ, (D:ℤ) ∣
      coeff79 (3*m+s) ((range (3*m+s+1)).filter (fun k => k%3 ≠ 0 ∧ k%3 ≠ s)) i := by
  obtain ⟨D,hD,hc,hd,hsize⟩ := factorialPart81 m
  refine ⟨D,hD,hsize,?_⟩
  intro i
  let A := (range (3*m+s+1)).filter (fun k => k%3 ≠ 0 ∧ k%3 ≠ s)
  let f := fun j : ℕ => 3 - s + 3*j
  have sub : (range m).image f ⊆ A := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    have := mem_range.mp hj
    simp only [A,mem_filter,mem_range,f]
    omega
  have inj : Set.InjOn f ↑(range m) := by
    intro j _ k _ h
    unfold f at h
    omega
  unfold coeff79
  apply dvd_mul_of_dvd_right
  apply dvd_trans _ (prod_dvd_prod_of_subset _ A (fun h => (i:ℤ)-h) sub)
  rw [prod_image inj]
  simp only [f,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,←sub_sub]
  exact progression81 m 3 D ((i:ℤ)-(↑(3-s : ℕ):ℤ)) hD hc hd

end Stage81

#print axioms Stage81.progression81
#print axioms Stage81.factorialPart81
#print axioms Stage81.common81
