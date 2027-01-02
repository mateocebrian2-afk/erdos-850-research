import Main116

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2400000

theorem supportAnchor117 {u v z M i p : ℕ} (hv : 0<v) (hl : layer114 u v M z)
    (hi : i≤2) (hp : p.Prime) (hd : p∣M) (ht : p∣target114 z u v i) : p∣z+i := by
  let c := (poly112 z u v i).gcd v
  let y := z+u*block95 z/v
  have hc : 0<c := Nat.gcd_pos_of_pos_right _ hv
  have hco : (target114 z u v i).Coprime (v/c) := Nat.coprime_div_gcd_div_gcd hc
  have hy : v*y=v*z+u*block95 z := by
    unfold y
    rw [mul_add,Nat.mul_div_cancel' (dvd_mul_of_dvd_right hl.1 _)]
  have he : (v/c)*(y+i)=(z+i)*target114 z u v i := by
    apply Nat.mul_left_cancel hc
    rw [←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),mul_left_comm c,
      show c*target114 z u v i=poly112 z u v i from Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      mul_add,hy]
    interval_cases i <;> norm_num [poly112,block95] <;> ring
  apply ((hl.2.1 i hi).2.2 p hp hd).mpr
  apply (hco.of_dvd_left ht).dvd_of_dvd_mul_left
  rw [he]
  exact dvd_mul_of_dvd_right ht _

theorem polyAnchor117 {u v z i d : ℕ} (h : d∣target114 z u v i) :
    d∣poly112 z u v i := by
  exact h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))

theorem unitAnchor117 {u v z i p : ℕ} (hc : u.Coprime v) (hp : p.Prime)
    (h : p∣target114 z u v i) : p.Coprime u := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hu
  have hv : p∣v := by
    have hz := polyAnchor117 h
    unfold poly112 at hz
    split_ifs at hz <;> exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hu _)).mp hz
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hu hv)

end Stage117
