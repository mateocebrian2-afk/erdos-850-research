import Divides79
import Size79

namespace Stage81
open Finset Stage79 Real
set_option maxHeartbeats 1800000

/-- An interpolation estimate for any subset of the integral nodes.
    Multiplication by one power of a unit identifies each retained
    monomial with the corresponding power in the moment polynomial. -/
theorem estimate81 (p b d K e : ℕ) (R : ℤ) (T : Finset ℕ) (f : ℕ → ℤ)
    (H : ℝ) (hp : p.Prime) (hb : 0<b) (hK : 0<K)
    (hT : T ⊆ Finset.range (K+1)) (hcard : d ≤ (T.card-1)*b)
    (hR : (p:ℤ)^b ∣ R-1)
    (hf : ∀ i ∈ T, R^e*f i ≡ R^i [ZMOD (p:ℤ)^d])
    (hne : ∑ i ∈ T, Stage79.coeff79 K (Finset.range (K+1) \ T) i * f i ≠ 0)
    (hsize : ∀ i ∈ T, |(f i:ℝ)| ≤ Real.exp H) :
    (d:ℝ)*Real.log p ≤ K*Real.log 2 + ((K:ℝ)+1-T.card)*Real.log K + H := by
  let A := range (K+1) \ T
  let S := ∑ i ∈ T, coeff79 K A i * f i
  have ha : A ⊆ range (K+1) := sdiff_subset
  have hc : T.card ≤ K+1 := by simpa only [card_range] using card_le_card hT
  have hac : A.card = K+1-T.card := by
    rw [show A=range (K+1) \ T by rfl,card_sdiff_of_subset hT,card_range]
  have hzero (i : ℕ) (hi : i ∈ range (K+1)) (ho : i ∉ T) : coeff79 K A i = 0 := by
    have hh : i ∈ A := mem_sdiff.mpr ⟨hi,ho⟩
    rw [coeff79,prod_eq_zero hh (sub_self _),mul_zero]
  have hr : ∑ i ∈ T, coeff79 K A i * R^i =
      ∑ i ∈ range (K+1), coeff79 K A i * R^i := by
    apply sum_subset hT
    intro i hi ho
    rw [hzero i hi ho,zero_mul]
  have hM := moments79 K A R
  rw [←hr,show K-A.card=T.card-1 by omega] at hM
  have hpow := pow_dvd_pow (p:ℤ) hcard
  rw [Nat.mul_comm (T.card-1),pow_mul] at hpow
  have hn := hpow.trans ((pow_dvd_pow_of_dvd hR (T.card-1)).trans hM)
  have he : R^e*S ≡ ∑ i ∈ T, coeff79 K A i * R^i [ZMOD (p:ℤ)^d] := by
    unfold S
    rw [mul_sum]
    apply sumCong79
    intro i hi
    rw [mul_left_comm]
    exact (hf i hi).mul_left _
  have hpI := Nat.prime_iff_prime_int.mp hp
  have hnot : ¬ (p:ℤ) ∣ R^e := by
    intro h
    have h1 := hpI.dvd_of_dvd_pow h
    have h2 := (dvd_pow_self _ hb.ne').trans hR
    apply hpI.not_dvd_one
    simpa using dvd_sub h1 h2
  have hd : (p:ℤ)^d ∣ S := hpI.pow_dvd_of_dvd_mul_left _ hnot
    (Int.modEq_zero_iff_dvd.mp (he.trans (Int.modEq_zero_iff_dvd.mpr hn)))
  have hlo : (p:ℤ)^d ≤ |S| := by
    apply Int.le_of_dvd (abs_pos.mpr hne)
    rcases le_total 0 S with hs|hs
    · rwa [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs]
      exact dvd_neg.mpr hd
  have hmass : ∑ i ∈ T, |coeff79 K A i| ≤ (2:ℤ)^K * (K:ℤ)^A.card := by
    apply le_trans _ (mass79 K A ha)
    exact sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => abs_nonneg _)
  have hm : ∑ i ∈ T, |(coeff79 K A i:ℝ)| ≤ (2:ℝ)^K * (K:ℝ)^A.card := by
    exact_mod_cast hmass
  have hhi : (p:ℝ)^d ≤ (2:ℝ)^K * (K:ℝ)^A.card * exp H := by
    apply le_trans (b:=|(S:ℝ)|) (by exact_mod_cast hlo)
    unfold S
    rw [Int.cast_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hm (exp_pos H).le)
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [Int.cast_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hsize i hi) (abs_nonneg _)
  have hp0 := hp.pos
  have hh := log_le_log (by positivity) hhi
  rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp,hac,Nat.cast_sub hc,Nat.cast_add,Nat.cast_one] at hh
  exact hh

end Stage81

#print axioms Stage81.estimate81
