import SmallBase100

/-! The even right exponent splits into two consecutive integers.
The generalized Fermat statement is kept as an explicit input. -/
namespace Stage100
set_option maxHeartbeats 1500000

def minusFermat100 : Prop :=
  ∀ Z T m n : ℕ, 1 < Z → 0 < T → 0 < m → 3 ≤ n → Odd n → Z^n ≠ 2^m*T^n+1

/-- This reduction is unconditional. The shift in the power of 2 is exact. -/
theorem evenReduction100 {A B b d u : ℕ} (hA : Odd A) (hB : 1 < B)
    (h4 : B%4 = 1) (hd : 0 < d) (hd2 : Even d) (he : B^d = 2^u*A^b+1) :
    3 ≤ u ∧ ∃ Z T : ℕ, 1 < Z ∧ 0 < T ∧ Z^b = 2^(u-2)*T^b+1 := by
  have hdv := even_iff_two_dvd.mp hd2
  have hu : 3 ≤ u := by
    have hu' := (smallBase100 hA hB h4 (by omega) he).2.2
    have hl := Nat.prime_two.factorization_pos_of_dvd hd.ne' hdv
    have hh := (Nat.prime_two.pow_dvd_iff_le_factorization (n:=B-1) (k:=2) (by omega)).mp
      (show 2^2 ∣ B-1 by omega)
    omega
  obtain ⟨k,rfl⟩ := hdv
  let X := B^k
  have hx : 1 < X := Nat.one_lt_pow (by omega : k ≠ 0) hB
  have hx4 : X%4 = 1 := by
    unfold X
    rw [Nat.pow_mod,h4,one_pow]
    decide
  let w := (X+1)/2
  have hw : X+1 = 2*w := by unfold w; omega
  have hw1 : 1 < w := by omega
  have hwo : Odd w := Nat.odd_iff.mpr (by unfold w; omega)
  have hc : Nat.Coprime w (w-1) := by rw [Nat.coprime_self_sub_right hw1.le]; simp
  have hf : (w-1)*w = 2^(u-2)*A^b := by
    rw [mul_comm 2 k,pow_mul] at he
    change X^2 = 2^u*A^b+1 at he
    have hpow : 2^u = 4*2^(u-2) := by
      rw [show 4 = 2^2 by decide, ←pow_add,Nat.add_sub_of_le (by omega : 2 ≤ u)]
    rw [hpow] at he
    nlinarith only [he,congrArg (· * (X+1)) hw,congrArg (· * w) hw,
      congrArg (· * w) (Nat.sub_add_cancel hw1.le)]
  have hdu := ((Nat.coprime_two_left.mpr hwo).pow_left (u-2)).dvd_of_dvd_mul_right
    (show 2^(u-2) ∣ (w-1)*w by rw [hf]; exact dvd_mul_right _ _)
  obtain ⟨t,ht⟩ := hdu
  have hct := hc.of_dvd_right (show t ∣ w-1 by rw [ht]; exact dvd_mul_left _ _)
  rw [ht,mul_assoc] at hf
  have htw := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(u-2)) hf
  obtain ⟨Z,hZ⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd w t) from Nat.isUnit_iff.mpr hct.gcd_eq_one)
    ((mul_comm _ _).trans htw)
  obtain ⟨T,hT⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd t w) from Nat.isUnit_iff.mpr hct.symm.gcd_eq_one) htw
  have hZ1 : 1 < Z := by
    by_contra! h
    have hm := Nat.pow_le_pow_left h b
    rw [one_pow] at hm
    omega
  have hT0 : 0 < T := by
    by_contra! h
    have hA0 : 0 < A^b := hA.pow.pos
    have hb : b ≠ 0 := by
      intro h0
      rw [h0,pow_zero] at hZ
      omega
    rw [show T=0 by omega,zero_pow hb] at hT
    rw [hT,zero_mul] at htw
    omega
  refine ⟨hu,Z,T,hZ1,hT0,?_⟩
  rw [←hZ,←hT,←ht,Nat.sub_add_cancel hw1.le]

theorem evenIndex100 {A B b d u : ℕ} (hm : minusFermat100) (hA : Odd A) (hB : 1 < B)
    (h4 : B%4 = 1) (hb : Odd b) (hd : 0 < d) (hd2 : Even d)
    (he : B^d = 2^u*A^b+1) : b = 1 := by
  obtain ⟨hu,Z,T,hZ,hT,heq⟩ := evenReduction100 hA hB h4 hd hd2 he
  by_contra hn
  have := Nat.odd_iff.mp hb
  exact hm Z T (u-2) b hZ hT (by omega) (by omega) hb heq

end Stage100
