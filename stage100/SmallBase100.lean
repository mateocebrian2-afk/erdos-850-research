import GapPower98

/-! Explicit bounds on the base in the second endpoint equation. -/
namespace Stage100
set_option maxHeartbeats 1500000

theorem valOne100 {z : ℕ} (h : z % 4 = 2) : z.factorization 2 = 1 := by
  have hp := Nat.prime_two
  have hv := hp.factorization_pos_of_dvd (show z ≠ 0 by omega) (by omega)
  have hn := mt ((hp.pow_dvd_iff_le_factorization (k:=2) (n:=z) (by omega)).mpr)
    (show ¬ 2^2 ∣ z by omega)
  omega

theorem valPair100 {z k : ℕ} (hz : 1 < z) (ho : Odd z) (hk : 0 < k) :
    (z^k-1).factorization 2 + (z^k+1).factorization 2 =
    (z-1).factorization 2 + (z+1).factorization 2 + k.factorization 2 := by
  have h2 := Nat.odd_iff.mp ho
  have hp := Nat.prime_two
  have hq := padicValNat.pow_two_sub_pow hz (by omega) (by omega)
    (by omega : 2*k ≠ 0) (even_two_mul k)
  have hzk := Nat.one_lt_pow hk.ne' hz
  have hz2k := Nat.one_lt_pow (by omega : 2*k ≠ 0) hz
  have he : z^(2*k)-1=(z^k-1)*(z^k+1) := by
    rw [mul_comm 2 k,pow_mul] at hz2k ⊢
    nlinarith only [Nat.sub_add_cancel hzk.le,congrArg (· * (z^k+1)) (Nat.sub_add_cancel hzk.le),
      Nat.sub_add_cancel hz2k.le]
  rw [one_pow,he,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
    ←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
    Nat.factorization_mul (by omega) (by omega),Nat.factorization_mul (by decide : 2≠0) hk.ne',
    Finsupp.add_apply,Finsupp.add_apply,hp.factorization_self] at hq
  omega

theorem valMinus100 {B d : ℕ} (hB : 1 < B) (h4 : B % 4 = 1) (hd : 0 < d) :
    (B^d-1).factorization 2 = (B-1).factorization 2 + d.factorization 2 := by
  have h := valPair100 hB (Nat.odd_iff.mpr (by omega)) hd
  have h4d : (B^d) % 4 = 1 := by rw [Nat.pow_mod,h4,one_pow]; decide
  rw [valOne100 (show (B^d+1)%4=2 by omega), valOne100 (show (B+1)%4=2 by omega)] at h
  omega

theorem smallBase100 {A B d u b : ℕ} (hA : Odd A) (hB : 1 < B) (h4 : B % 4 = 1)
    (hd : 2 ≤ d) (he : B^d = 2^u*A^b+1) :
    2^u ≤ d*(B-1) ∧ B^(d-1) ≤ d*A^b ∧ u = (B-1).factorization 2 + d.factorization 2 := by
  have ho : Odd (A^b) := hA.pow
  have hd0 : 0 < d := by omega
  have hBm : 0 < B-1 := by omega
  have h := valMinus100 hB h4 hd0
  rw [he,Nat.add_sub_cancel,Nat.factorization_mul (by positivity) ho.pos.ne',
    Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ A^b by have := Nat.odd_iff.mp ho; omega),
    add_zero] at h
  have hle : 2^u ≤ d*(B-1) := by
    apply Nat.le_of_dvd (by positivity)
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr
    rw [Nat.factorization_mul hd0.ne' hBm.ne',Finsupp.add_apply]
    omega
  refine ⟨hle, ?_, h⟩
  apply le_of_mul_le_mul_left _ hBm
  have hge : 1 ≤ B^(d-1) := Nat.pow_pos (by omega)
  have hex : B * B^(d-1) = B^d := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  nlinarith only [hge,hex,he,Nat.mul_le_mul_right (A^b) hle,
    congrArg (· * B^(d-1)) (Nat.sub_add_cancel hB.le)]

end Stage100
