import LiftThree108

/-! Initial terms of the expansion and a strict height bound. -/
namespace Stage108
set_option maxHeartbeats 2400000

theorem certificateThree108 {M Z a U d n V W : ℕ}
    (hz : M∣Z) (hU : M∣U) (hd : M.Coprime (3*d))
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2)
    (ha : M^n∣a)
    (hr : evalThree108 M d U+M^n*V=3*d*U+M^n*W) :
    d*Z ≡ U [MOD M^n] := by
  apply liftThree108 hz hU hd h ha
  have hh (u w : ℕ) : u+M^n*w ≡ u [MOD M^n] := by
    simpa only [add_zero] using ((dvd_mul_right (M^n) w).modEq_zero_nat.add_left u)
  exact (hh (3*d*U) W).symm.trans (hr ▸ hh (evalThree108 M d U) V)

theorem residueThree108 {M Z a : ℕ}
    (hm : 1≤M) (h3 : M%3=1) (hz : M∣Z)
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2) (ha : M^3∣a) :
    3*Z ≡ 12*M+40*M^2 [MOD M^3] := by
  have hcp : M.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  apply certificateThree108 (V:=960*M^2+1784*M) (W:=14400*M^3+1140)
    hz _ (hcp.mul_right hcp) h ha
  · unfold evalThree108
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 3*(1+k)-1=2+3*k by omega]
    ring
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _)

theorem heightThree108 {M Z a : ℕ} (hm : 41≤M) (h3 : M%3=1) (hz : M∣Z)
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2) (ha : M^3∣a) :
    12*M+40*M^2+2*M^3≤3*Z := by
  have hr := residueThree108 (by omega) h3 hz h ha
  have hlt : 12*M+40*M^2<M^3 := by
    nlinarith [Nat.mul_le_mul_right (M^2) hm,Nat.mul_le_mul_right M hm]
  have hu : M^2%3=1 := by rw [pow_two,Nat.mul_mod,h3]
  have hv : M^3%3=1 := by rw [pow_succ,Nat.mul_mod,hu,h3]
  have h1 : 12*M+40*M^2<3*Z := by
    by_contra! hle
    have := hr.eq_of_lt_of_lt (by omega) hlt
    omega
  have hh := hr.symm.add_le_of_lt h1
  have ht : 12*M+40*M^2+M^3 ≡ 3*Z [MOD M^3] := by
    have he := (dvd_refl (M^3)).modEq_zero_nat.add_left (12*M+40*M^2)
    rw [add_zero] at he
    exact he.trans hr.symm
  have := ht.add_le_of_lt (by omega)
  omega
end Stage108
