import Main116

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096



theorem crtFamily117 {v r m : ℕ} (h2V : v.Coprime 2) (h2R : Nat.Coprime 2 r)
    (h5R : Nat.Coprime 5 r) (hVR : v.Coprime r) (hr : r.Prime)
    (hcV : v.Coprime m) (hcR : r.Coprime m) (hc5 : Nat.Coprime 5 m)
    (hc2 : Nat.Coprime 2 m) (t : ℕ) :
    ∃ z : ℕ, v∣z ∧ 5∣z ∧ 2∣z+1 ∧ r∣z+2 ∧ z ≡ t [MOD m] := by
  obtain ⟨s,hs0,hs1⟩ := Nat.chineseRemainder (h2V.mul_left (by decide : Nat.Coprime 5 2)) 0 1
  obtain ⟨w,hw0,hw1⟩ := Nat.chineseRemainder ((hVR.mul_left h5R).mul_left h2R) s (r-2)
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder (((hcV.mul_left hc5).mul_left hc2).mul_left hcR) w t
  have hz0 := (hz.of_dvd (dvd_mul_right _ _)).trans hw0
  have hz1 := (hz0.of_dvd (dvd_mul_right _ _)).trans hs0
  have hz2 := (hz0.of_dvd (dvd_mul_left _ _)).trans hs1
  have hz3 := (hz.of_dvd (dvd_mul_left _ _)).trans hw1
  have hdv := Nat.modEq_zero_iff_dvd.mp hz1
  refine ⟨z,(dvd_mul_right _ _).trans hdv,(dvd_mul_left _ _).trans hdv,
    ((hz2.add_right 1).dvd_iff (dvd_refl _)).mpr (by decide),?_,hz'⟩
  exact ((hz3.add_right 2).dvd_iff (dvd_refl _)).mpr (by rw [Nat.sub_add_cancel hr.two_le])

end Stage117
