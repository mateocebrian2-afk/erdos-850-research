import CompareAnchor117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2400000

def slopeAnchor117 (u z i : ℕ) := u*(2*z+(3-i))

theorem taylorAnchor117 {i : ℕ} (hi : i≤2) (u v z d : ℕ) :
    poly112 (z+d) u v i = poly112 z u v i+slopeAnchor117 u z i*d+u*d^2 := by
  interval_cases i <;> norm_num [poly112,slopeAnchor117] <;> ring

theorem smallAnchor117 {p v b : ℕ} (hv : 0<v) (hp : p.Prime) (hb : v<2^b) :
    v.factorization p < b := by
  by_contra! h
  have hd := (pow_dvd_pow p h).trans (Nat.ordProj_dvd v p)
  exact hb.not_ge ((Nat.pow_le_pow_left hp.two_le b).trans (Nat.le_of_dvd hv hd))

theorem derivAnchor117 {u v z i p b : ℕ} (hu : 0<u) (hne : u≠v)
    (hu4 : u≠4*v) (hi : i≤2) (hp : p.Prime) (hb : v+4*u*(u+v)<2^b)
    (ht : p^b∣poly112 z u v i) : ¬p^b∣slopeAnchor117 u z i := by
  intro hd
  have he : slopeAnchor117 u z i ^ 2 + 4*u*v =
      (if i=1 then 4*u*u else u*u) + 4*u*poly112 z u v i := by
    interval_cases i <;> norm_num [poly112,slopeAnchor117] <;> ring
  have h1 := (dvd_pow hd (by decide : (2:ℕ)≠0)).modEq_zero_nat.add_right (4*u*v)
  rw [he,zero_add] at h1
  have h2 := h1.symm.trans ((dvd_mul_of_dvd_right ht (4*u)).modEq_zero_nat.add_left
    (if i=1 then 4*u*u else u*u))
  rw [add_zero] at h2
  have hs := hb.trans_le (Nat.pow_le_pow_left hp.two_le b)
  have he' := h2.eq_of_lt_of_lt (by nlinarith) (by split_ifs <;> nlinarith)
  split_ifs at he'
  · exact hne (Nat.mul_left_cancel (by positivity : 0<4*u) he'.symm)
  exact hu4 (Nat.mul_left_cancel hu (show u*u=u*(4*v) by rw [←he'];ring))

end Stage117
