import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! If two factors of a cube are both 1 modulo M, the smaller
coefficient is strictly less than twice the cube of the old one. -/
namespace Stage103
set_option maxHeartbeats 1400000

theorem cubeFactors103 {M t j k : ℕ} (hm : 0<M) (ht : 0<t) (_hj : 0<j)
    (hk : j≤k) (he : (j*M+1)*(k*M+1)=(t*M+1)^3) : j<2*t^3 := by
  have hh : j*k*M+(j+k)=(t^3*M+3*t^2)*M+3*t := by
    apply Nat.eq_of_mul_eq_mul_right hm
    apply Nat.add_right_cancel (m:=1)
    calc
      _ = (j*M+1)*(k*M+1) := by ring
      _ = (t*M+1)^3 := he
      _ = _ := by ring
  have hp : 3*t<j+k := by
    by_contra! h
    have hu : j*k≤3*t^2 := by
      have ha : (j+k)^2≤(3*t)^2 := Nat.pow_le_pow_left h 2
      have hb : 4*j*k≤(j+k)^2 := by
        have hc : 4*(j:ℤ)*k≤((j:ℤ)+k)^2 := by nlinarith [sq_nonneg ((j:ℤ)-k)]
        exact_mod_cast hc
      rw [mul_pow] at ha
      rw [mul_assoc] at hb
      omega
    have hv := Nat.mul_le_mul_right M hu
    rw [add_mul] at hh
    have ht' := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (n:=3) ht) hm) hm
    omega
  have hd : M∣j+k-3*t := by
    have h1 := dvd_mul_left M (t^3*M+3*t^2)
    have h2 := dvd_mul_left M (j*k)
    have h3 := Nat.dvd_sub h1 h2
    rwa [show (t^3*M+3*t^2)*M - j*k*M = j+k-3*t by omega] at h3
  have hM := Nat.le_of_dvd (show 0<j+k-3*t by omega) hd
  have hu : j*k<t^3*M+3*t^2 := Nat.lt_of_mul_lt_mul_right (show j*k*M<(t^3*M+3*t^2)*M by omega)
  by_contra! h
  have hv : t^2≤t^3*t := by
    rw [←pow_succ]
    exact Nat.pow_le_pow_right ht (by decide)
  have hlo : t^3*M+3*t^2≤j*k := by
    calc
      _ ≤ t^3*M+3*(t^3*t) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _
      _ = t^3*(M+3*t) := by ring
      _ ≤ t^3*(2*k) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*t^3*k := by ring
      _ ≤ j*k := Nat.mul_le_mul_right k h
  exact Nat.not_lt_of_ge hlo hu

theorem cubeOne103 {M j k : ℕ} (hm : 0<M) (hj : 0<j) (hk : j≤k)
    (he : (j*M+1)*(k*M+1)=(M+1)^3) : j=1 := by
  have h := cubeFactors103 (t:=1) hm (by decide) hj hk (by simpa only [one_mul] using he)
  omega

end Stage103
