import SmallBase100

/-! Reduction to the odd-exponent part of Størmer–Ljunggren.
The classical result is an explicit hypothesis only in the final theorem. -/
namespace Stage100
set_option maxHeartbeats 1500000

/-- In particular, this applies to a = 1 by the second elimination in flipOrder99. -/
theorem fourDiv100 {A B b d u : ℕ} (hA : Odd A) (hB : 1 < B)
    (h4 : B % 4 = 1) (hd : 0 < d) (hu : 2 ≤ u)
    (he : B^d = 2^u*A^b+1) (ht : B ∣ 2^u-1) : 4 ∣ d := by
  have ho : Odd (A^b) := hA.pow
  have h := valMinus100 hB h4 hd
  rw [he,Nat.add_sub_cancel,Nat.factorization_mul (by positivity) ho.pos.ne',
    Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ A^b by have := Nat.odd_iff.mp ho; omega),
    add_zero] at h
  by_contra hn
  have h2 := mt (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hd.ne').mpr hn
  have hle : 2^u ≤ 2*(B-1) := by
    have hh := Nat.le_of_dvd (show 0 < B-1 by omega)
      ((Nat.prime_two.pow_dvd_iff_le_factorization (n:=B-1) (by omega)).mpr le_rfl)
    rw [h,pow_add,mul_comm]
    have hz := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d.factorization 2 ≤ 1)
    exact Nat.mul_le_mul (by simpa using hz) hh
  have h4u : 4 ∣ 2^u := pow_dvd_pow _ hu
  have hp := Nat.one_lt_pow (show u ≠ 0 by omega) (by decide : 1 < 2)
  obtain ⟨k,hk⟩ := ht
  rcases (show k=0 ∨ k=1 ∨ 2 ≤ k by omega) with hk'|hk'|hk'
  · rw [hk',mul_zero] at hk
    omega
  · rw [hk',mul_one] at hk
    omega
  have := Nat.mul_le_mul_left B hk'
  omega

/-- A fourth-power exponent forces the odd part of the upper quadratic
factor to be a full b-th power. This implication is unconditional. -/
theorem stormerReduction100 {A B b d u : ℕ} (hB : 1 < B) (ho : Odd B)
    (hd : 0 < d) (h4 : 4 ∣ d) (he : B^d = 2^u*A^b+1) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x^2+1 = 2*y^b := by
  obtain ⟨k,rfl⟩ := h4
  let x := B^k
  have hx : 1 < x := Nat.one_lt_pow (by omega : k ≠ 0) hB
  have hx2 := Nat.one_lt_pow (by decide : 2 ≠ 0) hx
  have hxo : Odd x := ho.pow
  have hmod : x^2 % 4 = 1 := by
    have := Nat.odd_iff.mp hxo
    rw [Nat.pow_mod]
    rcases (show x%4=1 ∨ x%4=3 by omega) with hh|hh <;> rw [hh]
  let w := (x^2+1)/2
  have hw : x^2+1 = 2*w := by unfold w; omega
  have hw1 : 1 < w := by omega
  have hwo : Odd w := Nat.odd_iff.mpr (by unfold w; omega)
  have hc := Nat.coprime_two_right.mpr hwo
  have hcw : Nat.Coprime w (2*(x^2-1)) := by
    have hc' : Nat.Coprime w (w-1) := by rw [Nat.coprime_self_sub_right hw1.le]; simp
    rw [show x^2-1 = 2*(w-1) by omega]
    exact hc.mul_right (hc.mul_right hc')
  have hf : 2*(x^2-1)*w = 2^u*A^b := by
    rw [mul_comm 4 k,pow_mul] at he
    change x^4 = 2^u*A^b+1 at he
    nlinarith only [he,congrArg (· * (x^2-1)) hw,
      congrArg (· * (x^2+1)) (Nat.sub_add_cancel hx2.le)]
  have hdu := (hc.symm.pow_left u).dvd_of_dvd_mul_right
    (show 2^u ∣ 2*(x^2-1)*w by rw [hf]; exact dvd_mul_right _ _)
  obtain ⟨t,ht⟩ := hdu
  have hct := hcw.of_dvd_right (show t ∣ 2*(x^2-1) by rw [ht]; exact dvd_mul_left _ _)
  rw [ht,mul_assoc,mul_comm t w] at hf
  have htw := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^u) hf
  obtain ⟨y,hy⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd w t) from Nat.isUnit_iff.mpr hct.gcd_eq_one) htw
  refine ⟨x,y,hx,?_,by rwa [←hy]⟩
  by_contra! h
  have hm := Nat.pow_le_pow_left h b
  rw [one_pow] at hm
  omega

/-- Odd case of the classical Størmer–Ljunggren theorem, used as an input. -/
def stormerOdd100 : Prop :=
  ∀ x y n : ℕ, 1 < x → 1 < y → 3 ≤ n → Odd n → x^2+1 ≠ 2*y^n

theorem stormerIndex100 {A B b d u : ℕ} (hs : stormerOdd100)
    (hB : 1 < B) (ho : Odd B) (hb : Odd b) (hd : 0 < d)
    (h4 : 4 ∣ d) (he : B^d = 2^u*A^b+1) : b = 1 := by
  by_contra hn
  have := Nat.odd_iff.mp hb
  obtain ⟨x,y,hx,hy,hxy⟩ := stormerReduction100 hB ho hd h4 he
  exact hs x y b hx hy (by omega) hb hxy

end Stage100
