import ImageProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

theorem differenceProfile118 {u v M z a b : ℕ}
    (h0 : a ≡ poly112 z u v 0 [MOD M]) (h2 : b ≡ poly112 z u v 2 [MOD M]) :
    2*u*(z+1)+b ≡ a [MOD M] := by
  refine ((h2.add_left _).trans ?_).trans h0.symm
  rw [show 2*u*(z+1)+poly112 z u v 2=poly112 z u v 0 by norm_num [poly112];ring]

theorem preimageProfile118 {d a b N : ℕ} (hm : 0<N) (hd : d∣N)
    (h : a ≡ b [MOD d]) : ∃ z : ℕ, d*z+b ≡ a [MOD N] := by
  have he : a+b*N ≡ b [MOD d] := by
    have hh := (dvd_mul_of_dvd_right hd b).modEq_zero_nat.add_left a
    rw [add_zero] at hh
    exact hh.trans h
  have hb : b ≤ a+b*N := (Nat.le_mul_of_pos_right b hm).trans (Nat.le_add_left _ _)
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' hb).mp he.symm
  refine ⟨z,?_⟩
  rw [←hz,Nat.sub_add_cancel hb]
  simpa only [add_zero] using ((dvd_mul_left N b).modEq_zero_nat.add_left a)

theorem linearProfile118 {u v M N z a b : ℕ} (hu : 0<u)
    (hn : 0<N) (hd : 2*u*M∣N)
    (ha : a ≡ poly112 z u v 0 [MOD 2*u*M]) (hb : b ≡ poly112 z u v 2 [MOD 2*u*M]) :
    ∃ w : ℕ, w ≡ z [MOD M] ∧ 2*u*(w+1)+b ≡ a [MOD N] := by
  have h := differenceProfile118 ha hb
  have h' : a ≡ 2*u+b [MOD 2*u] := by
    apply (h.symm.of_dvd (dvd_mul_right _ _)).trans
    rw [mul_add,mul_one]
    have hz := (dvd_mul_right (2*u) z).modEq_zero_nat.add_right (2*u)
    rw [zero_add] at hz
    exact hz.add_right b
  obtain ⟨w,hw⟩ := preimageProfile118 hn ((dvd_mul_right _ _).trans hd) h'
  rw [←add_assoc,←mul_add_one] at hw
  refine ⟨w,?_,hw⟩
  have ht := Nat.ModEq.add_right_cancel' b ((hw.of_dvd hd).trans h.symm)
  exact Nat.ModEq.add_right_cancel' 1
    (Nat.ModEq.mul_left_cancel' (Nat.mul_pos (by decide : 0<2) hu).ne' ht)

end Stage118
