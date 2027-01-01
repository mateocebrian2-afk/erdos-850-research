import Pair81
import Factor81

namespace Stage81
open Finset Stage79
set_option maxHeartbeats 2000000

/-- Cancel a common integer factor before applying the moment congruence.
    The factor need not be a unit modulo p. -/
theorem normalizedDiv81 (p b d s m : ℕ) (x z R : ℤ)
    (hp : p.Prime) (hb : 0<b) (hs : s=1 ∨ s=2) (hd : d≤(2*m+1)*b)
    (hR : (p:ℤ)^b ∣ R-1) (hx : R^s ≡ x [ZMOD (p:ℤ)^d])
    (hz : R^3*z ≡ 1 [ZMOD (p:ℤ)^d]) :
    ∃ D : ℕ, 0<D ∧ m.factorial ≤ 2^m*D ∧ (D:ℤ)*(p:ℤ)^d ∣ pair81 s m x z := by
  obtain ⟨D,hD,hfac,hdiv⟩ := common81 s m hs
  let K := 3*m+s
  let A := holes81 s m
  have hh : ∀ i : ℕ, ∃ t : ℤ, coeff79 K A i = D*t := hdiv
  choose f hf using hh
  have hD' : (D:ℤ) ≠ 0 := by positivity
  have H := normalizedMoments79 K A R D f hD' (fun i _ => hf i)
  have he : ∑ k ∈ range (K+1), f k*R^k =
      ∑ j ∈ range (m+1), (f (3*j)*R^(3*j)+f (3*j+s)*R^(3*j+s)) := by
    rw [←pairBlocks81 (fun k => f k * R^k) s m hs]
    apply sum_congr rfl
    intro k hk
    by_cases h : k%3=0 ∨ k%3=s
    · rw [if_pos h]
    · have hA : k ∈ A := mem_filter.mpr ⟨hk,not_or.mp h⟩
      have hh' : coeff79 K A k = 0 := by
        rw [coeff79,prod_eq_zero hA (sub_self _),mul_zero]
      rw [hf] at hh'
      rw [if_neg h,(mul_eq_zero.mp hh').resolve_left hD',zero_mul]
  have hcnt : K-A.card = 2*m+1 := pairSupport81 s m hs
  rw [hcnt,he] at H
  have hpow := pow_dvd_pow (p:ℤ) hd
  rw [Nat.mul_comm (2*m+1),pow_mul] at hpow
  have hn := hpow.trans ((pow_dvd_pow_of_dvd hR (2*m+1)).trans H)
  let B := ∑ j ∈ range (m+1), (f (3*j)+f (3*j+s)*x)*z^(m-j)
  have hc : R^(3*m)*B ≡
      ∑ j ∈ range (m+1), (f (3*j) * R^(3*j) + f (3*j+s) * R^(3*j+s))
        [ZMOD (p:ℤ)^d] := by
    unfold B
    rw [mul_sum]
    apply sumCong79
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have h0 := liftRow79 hj' hz (f (3*j)) 0
    rw [pow_zero,mul_one,Nat.add_zero] at h0
    have h2 := liftRow79 hj' hz (f (3*j+s)) s
    have h2' := (((hx.symm.mul_left (f (3*j+s))).mul_right (z^(m-j))).mul_left
      (R^(3*m))).trans h2
    rw [add_mul,mul_add]
    exact h0.add h2'
  have hpI := Nat.prime_iff_prime_int.mp hp
  have hnot : ¬ (p:ℤ) ∣ R^(3*m) := by
    intro H'
    have h1 := hpI.dvd_of_dvd_pow H'
    have h2 := (dvd_pow_self _ hb.ne').trans hR
    apply hpI.not_dvd_one
    simpa using dvd_sub h1 h2
  have hdB : (p:ℤ)^d ∣ B := hpI.pow_dvd_of_dvd_mul_left _ hnot
    (Int.modEq_zero_iff_dvd.mp (hc.trans (Int.modEq_zero_iff_dvd.mpr hn)))

  have heq : pair81 s m x z = (D:ℤ)*B := by
    unfold B pair81
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    change (coeff79 K A (3*j)+coeff79 K A (3*j+s)*x)*z^(m-j) = _
    rw [hf,hf]
    ring
  refine ⟨D,hD,hfac,?_⟩
  rw [heq]
  exact mul_dvd_mul_left (D:ℤ) hdB

end Stage81
#print axioms Stage81.normalizedDiv81
