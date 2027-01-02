import TraceRigid118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2600000

def formRigid118 (u v n s t : ℕ) (k : ℤ) : ℤ :=
  (s:ℤ)^2 - k^n * traceRigid118 u v n * t * s + (k^2*u*v)^n*t^2

theorem neRigid118 {u v n s t : ℕ} {k : ℤ} (hv : 0<v) (hne : u≠v)
    (hn : 0<n) (hc : u.Coprime s) (ht : 0<t) (hk : k≠0) :
    formRigid118 u v n s t k ≠ 0 := by
  intro h
  unfold formRigid118 at h
  have hh : (u:ℤ) ∣ (s:ℤ)^2 := by
    have h1 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvdTraceRigid118 u v hn) (k^n)) (t:ℤ)) (s:ℤ)
    have h2 := dvd_mul_of_dvd_left
      (dvd_pow (dvd_mul_of_dvd_left (dvd_mul_left (u:ℤ) (k^2)) (v:ℤ)) hn.ne') ((t:ℤ)^2)
    convert dvd_sub h1 h2 using 1
    linarith
  have hd : u ∣ s^2 := by exact_mod_cast hh
  have he := (hc.pow_right 2).eq_one_of_dvd hd
  subst u
  rw [Nat.cast_one,mul_one,mul_pow,←pow_mul, mul_comm 2 n,pow_mul] at h
  have hf := strictRigid118 (v:=v) (by omega) hn
  have hp := mul_lt_mul_of_pos_left hf (show 0<(k^n*(t:ℤ))^2 by positivity)
  have heq : (2*(s:ℤ) - k^n*t*traceRigid118 1 v n)^2 =
      (k^n*t)^2*(traceRigid118 1 v n^2 - 4*(v:ℤ)^n) := by
    linear_combination 4*h
  rw [mul_sub] at heq
  exact (not_lt.mpr (sq_nonneg _)) (heq.trans_lt (sub_neg.mpr hp))

end Stage118
