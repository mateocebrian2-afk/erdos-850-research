import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A nontrivial product decomposition of a square with both
residues equal to one forces a sharp quadratic bound on the modulus. -/
namespace Stage103
set_option maxHeartbeats 1400000

theorem squareFactors103 {M t j k : ℕ} (hm : 0<M) (_ht : 0<t)
    (hj : 0<j) (hk : 0<k) (hne : j≠t) (he : (j*M+1)*(k*M+1)=(t*M+1)^2) :
    M+2*t≤t^2 := by
  have hh : j*k*M+(j+k)=t^2*M+2*t := by
    apply Nat.eq_of_mul_eq_mul_right hm
    apply Nat.add_right_cancel (m:=1)
    calc
      _ = (j*M+1)*(k*M+1) := by ring
      _ = (t*M+1)^2 := he
      _ = _ := by ring
  have hp : 2*t<j+k := by
    by_contra! h
    have hu : t^2≤j*k :=
      Nat.le_of_mul_le_mul_right (show t^2*M≤j*k*M by omega) hm
    have hu' := Nat.mul_le_mul_left j h
    rw [mul_add] at hu'
    have hm' : (j:ℤ)^2 + (t:ℤ)^2 ≤ (j:ℤ)*(2*t) := by
      exact_mod_cast (show j^2+t^2≤j*(2*t) by rw [sq j]; omega)
    have hne' : (j:ℤ)-t≠0 := by omega
    nlinarith [sq_pos_of_ne_zero hne']
  have hd : M∣j+k-2*t := by
    have h3 := Nat.dvd_sub (dvd_mul_left M (t^2)) (dvd_mul_left M (j*k))
    rwa [show t^2*M - j*k*M = j+k-2*t by omega] at h3
  have hM := Nat.le_of_dvd (show 0<j+k-2*t by omega) hd
  have hu : j*k<t^2 := Nat.lt_of_mul_lt_mul_right (show j*k*M<t^2*M by omega)
  have hlo : j+k≤j*k+1 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    nlinarith
  omega

end Stage103
