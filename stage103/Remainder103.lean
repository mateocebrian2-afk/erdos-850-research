import GapRank98
import Mathlib.Tactic.Ring

/-! Any nontrivial divisor jM+1 of (tM+1)^3 yields a short
integer remainder. The conclusion depends on no factorization of M. -/
namespace Stage103
open Stage98
set_option maxHeartbeats 1300000

theorem cubeRemainder103 {M t j : ℕ} (ht : 0<t) (hj : 0<j)
    (hj' : j<2*t^3) (hne : j≠t) (hd : j*M+1 ∣ (t*M+1)^3) :
    1<t ∧ M<4*t^6 := by
  have ht1 : 1<t := by
    by_contra! h
    rw [show t=1 by omega] at hj'
    omega
  have h0 : (j*(t*M+1))^3 ≡ 0 [MOD j*M+1] := by
    rw [mul_pow]
    exact (dvd_mul_of_dvd_right hd (j^3)).modEq_zero_nat
  have hh : j*(t*M+1)+t=t*(j*M+1)+j := by ring
  refine ⟨ht1,?_⟩
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · let A := j*(t*M+1)
    let B := t-j
    have hh' : A+B=t*(j*M+1) := by unfold A B; omega
    have hu : j*M+1 ∣ A+B := by rw [hh']; exact dvd_mul_left _ _
    have hv : j*M+1 ∣ A^3+B^3+A*B*(A+B) := by
      rw [show A^3+B^3+A*B*(A+B)=(A+B)*(A^2+B^2) by ring]
      exact dvd_mul_of_dvd_left hu _
    have hw := (Nat.dvd_add_left (dvd_mul_of_dvd_right hu (A*B))).mp hv
    have hz : j*M+1∣B^3 := (Nat.dvd_add_right (show j*M+1∣A^3 from
       Nat.modEq_zero_iff_dvd.mp h0)).mp hw
    have h1 := Nat.le_of_dvd (by exact Nat.pow_pos (by unfold B; omega : 0<B)) hz
    have h2 := Nat.pow_le_pow_left (show B≤t by unfold B; omega) 3
    have := Nat.le_mul_of_pos_left M hj
    have := Nat.pow_le_pow_right ht (show 3≤6 by decide)
    omega
  · have hm : j*(t*M+1) ≡ j-t [MOD j*M+1] := by
      rw [show j*(t*M+1)=t*(j*M+1)+(j-t) by omega]
      simpa only [zero_add] using (dvd_mul_left (j*M+1) t).modEq_zero_nat.add_right (j-t)
    have hd' := Nat.modEq_zero_iff_dvd.mp ((hm.pow 3).symm.trans h0)
    have h1 := Nat.le_of_dvd (by exact Nat.pow_pos (by omega : 0<j-t)) hd'
    have h2 := Nat.pow_le_pow_left (show j-t≤j by omega) 3
    have h3 := Nat.pow_le_pow_left hj'.le 2
    have h4 : j^2 ≤ 4*t^6 := by nlinarith
    have h5 : M<j^2 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=j)
      rw [show j*j^2=j^3 by ring]
      omega
    omega
end Stage103
