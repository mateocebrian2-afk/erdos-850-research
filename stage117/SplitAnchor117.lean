import Main116

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2400000

theorem powerAnchor117 {p a b h : ℕ} (hp : p.Prime) (hd : p^(2*h)∣a*b) :
    p^h∣a ∨ p^h∣b := by
  by_cases ha : a=0
  · exact Or.inl (ha.symm ▸ dvd_zero _)
  by_cases hb : b=0
  · exact Or.inr (hb.symm ▸ dvd_zero _)
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero ha hb),Nat.factorization_mul ha hb,
    Finsupp.add_apply] at hd
  rw [hp.pow_dvd_iff_le_factorization ha,hp.pow_dvd_iff_le_factorization hb]
  omega

theorem compareAnchor117 {u v z w i p h : ℕ} (hi : i≤2)
    (hp : p.Prime) (hc : p.Coprime u)
    (ha : p^(2*h)∣poly112 z u v i) (hb : p^(2*h)∣poly112 w u v i) :
    z ≡ w [MOD p^h] ∨ p^h∣z+w+(3-i) := by
  have aux (a b : ℕ) (hle : b≤a) (ha' : p^(2*h)∣poly112 a u v i)
      (hb' : p^(2*h)∣poly112 b u v i) :
      a ≡ b [MOD p^h] ∨ p^h∣a+b+(3-i) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
    have he : poly112 (b+d) u v i = poly112 b u v i + u*(d*(b+d+b+(3-i))) := by
      interval_cases i <;> norm_num [poly112] <;> ring
    rw [he] at ha'
    have h := (hc.pow_left (2*h)).dvd_of_dvd_mul_left ((Nat.dvd_add_right hb').mp ha')
    rcases powerAnchor117 hp h with hh|hh
    · exact Or.inl (by simpa only [add_zero] using hh.modEq_zero_nat.add_left b)
    exact Or.inr hh
  rcases le_total z w with h|h
  · rcases aux w z h hb ha with h'|h'
    · exact Or.inl h'.symm
    exact Or.inr (by rwa [add_comm z w])
  exact aux z w h ha hb

end Stage117
