import CenterRigid118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2600000

def pairFormRigid118 (u v n s : ℕ) (t k : ℤ) : ℤ :=
  (s:ℤ)^2 - k^n * traceRigid118 u v n * t * s + (k^2*u*v)^n*t^2

theorem pairNeRigid118 {u v n s : ℕ} {t k : ℤ} (hv : 0<v) (hne : u≠v)
    (hn : 0<n ∨ (u≠1 ∧ (u:ℤ)∣t)) (hc : u.Coprime s) (ht : t≠0) (hk : k≠0) :
    pairFormRigid118 u v n s t k ≠ 0 := by
  intro h
  unfold pairFormRigid118 at h
  rcases hn with hn|hn
  case inr =>
    have hh : (u:ℤ) ∣ (s:ℤ)^2 := by
      have h1 := dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right hn.2 (k^n * traceRigid118 u v n)) (s:ℤ)
      have h2 := dvd_mul_of_dvd_right (dvd_pow hn.2 (by decide : (2:ℕ)≠0)) ((k^2*u*v)^n)
      convert dvd_sub h1 h2 using 1
      linarith
    have hd : u ∣ s^2 := by exact_mod_cast hh
    exact hn.1 ((hc.pow_right 2).eq_one_of_dvd hd)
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
  have hp := mul_lt_mul_of_pos_left hf (show 0<(k^n*(t:ℤ))^2 from sq_pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hk) ht))
  have heq : (2*(s:ℤ) - k^n*t*traceRigid118 1 v n)^2 =
      (k^n*t)^2*(traceRigid118 1 v n^2 - 4*(v:ℤ)^n) := by
    linear_combination 4*h
  rw [mul_sub] at heq
  exact (not_lt.mpr (sq_nonneg _)) (heq.trans_lt (sub_neg.mpr hp))

theorem pairProductRigid118 {m z u v j : ℕ} (hj : j≤2) (hj1 : j≠1)
    (hd : m∣poly112 z u v j) :
    (poly112 z u v 1 : ZMod m)*poly112 z u v (2-j) = -2*u*v := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rcases (by omega : j=0 ∨ j=2) with rfl|rfl <;> norm_num [poly112] at hz ⊢
  · linear_combination ((u:ZMod m)*z^2+v)*hz
  · linear_combination ((u:ZMod m)*z^2+4*u*z+4*u+v)*hz

end Stage118
