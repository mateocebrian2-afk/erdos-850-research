import Main116

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2400000

theorem digitAnchor117 {p c : ℕ} (hp : p.Prime) (hc : ¬p∣c) (y : ℕ) :
    ∃ s : ℕ, p∣y+c*s := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a,ha⟩ := (ZMod.isUnit_iff_coprime c p).mpr (hp.coprime_iff_not_dvd.mpr hc).symm
  let r : ZMod p := ↑(a⁻¹)*(-↑y)
  refine ⟨r.val,?_⟩
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,←ha]
  unfold r
  rw [←mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul,add_neg_cancel]

theorem scaleAnchor117 {v p L b m a : ℕ}
    (hv : v.factorization p < b) (ha : a<b) (hm : 3*b≤m) (s : ℕ) :
    v*(L*p^b)∣p^(m-a)*((v/p^(v.factorization p)*L)*s) := by
  have hd : p^(v.factorization p+b)∣p^(m-a) := pow_dvd_pow _ (by omega)
  conv => rhs;rw [←mul_assoc]
  apply dvd_mul_of_dvd_left _ s
  apply dvd_trans _ (Nat.mul_dvd_mul hd (dvd_refl _))
  rw [pow_add]
  conv =>
    lhs
    lhs
    rw [←Nat.ordProj_mul_ordCompl_eq_self v p]
  exact dvd_of_eq (by ring)

end Stage117
