import HeightThree108

/-! Order 4 of the auxiliary quadratic expansion. -/
namespace Stage108
set_option maxHeartbeats 6000000

theorem order4Three108 {M Z a : ℕ} (hm : 382≤M) (h3 : M%3=1) (hz : M∣Z)
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2) (ha : M^4∣a) :
    M^4 < 9*Z := by
  let U := 36*M+120*M^2+380*M^3
  have hcp : M.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hd : M.Coprime (3*9) := by
    exact hcp.pow_right 3
  have hU : M∣U := by
    exact ⟨36+120*M+380*M^2,by unfold U;ring⟩
  have hr : 9*Z ≡ U [MOD M^4] := by
    apply certificateThree108 (V:=50820*M+26960*M^2+45600*M^3) (W:=31824+1299600*M^4) hz hU hd h ha
    have hh : (3*M-1)^2+6*M=9*M^2+1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤M by omega)
      rw [show 3*(1+k)-1=2+3*k by omega]
      ring
    have hf := congrArg (· * U^2) hh
    unfold evalThree108
    unfold U at hf ⊢
    linarith only [hf]
  have hlt : U<M^4 := by
    unfold U
    linarith only [hm,Nat.mul_le_mul_right (M^1) hm,Nat.mul_le_mul_right (M^2) hm,Nat.mul_le_mul_right (M^3) hm,
      show 0≤M^1 by positivity,show 0≤M^2 by positivity,show 0≤M^3 by positivity]
  have hne : 9*Z≠U := by
    intro he
    have hp : M ≡ 1 [MOD 3] := h3
    have hv : U ≡ 536 [MOD 3] := by
      unfold U
      exact ((hp.mul_left 36).add ((hp.pow 2).mul_left 120)).add ((hp.pow 3).mul_left 380)
    have hu := hv.dvd_iff (dvd_refl _)
    have hq := hu.mp (show 3∣U by rw [←he];exact dvd_mul_of_dvd_left (by decide) _)
    omega
  have hl : U < 9*Z := by
    by_contra! hle
    exact hne (hr.eq_of_lt_of_lt (by omega) hlt)
  have := hr.symm.add_le_of_lt hl
  have hu : 0<U := by unfold U;positivity
  omega

end Stage108
