import HeightThree108

/-! Order 5 of the auxiliary quadratic expansion. -/
namespace Stage108
set_option maxHeartbeats 6000000

theorem order5Three108 {M Z a : ℕ} (hm : 3538≤M) (h3 : M%3=1) (hz : M∣Z)
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2) (ha : M^5∣a) :
    M^5 < 27*Z := by
  let U := 108*M+360*M^2+1140*M^3+3536*M^4
  have hcp : M.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hd : M.Coprime (3*27) := by
    exact hcp.pow_right 4
  have hU : M∣U := by
    exact ⟨108+360*M+1140*M^2+3536*M^3,by unfold U;ring⟩
  have hr : 27*Z ≡ U [MOD M^5] := by
    apply certificateThree108 (V:=1420128*M+749856*M^2+1259504*M^3+2461056*M^4) (W:=879228+112529664*M^5) hz hU hd h ha
    have hh : (3*M-1)^2+6*M=9*M^2+1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤M by omega)
      rw [show 3*(1+k)-1=2+3*k by omega]
      ring
    have hf := congrArg (· * U^2) hh
    unfold evalThree108
    unfold U at hf ⊢
    linarith only [hf]
  have hlt : U<M^5 := by
    unfold U
    linarith only [hm,Nat.mul_le_mul_right (M^1) hm,Nat.mul_le_mul_right (M^2) hm,Nat.mul_le_mul_right (M^3) hm,Nat.mul_le_mul_right (M^4) hm,
      show 0≤M^1 by positivity,show 0≤M^2 by positivity,show 0≤M^3 by positivity,show 0≤M^4 by positivity]
  have hne : 27*Z≠U := by
    intro he
    have hp : M ≡ 1 [MOD 3] := h3
    have hv : U ≡ 5144 [MOD 3] := by
      unfold U
      exact (((hp.mul_left 108).add ((hp.pow 2).mul_left 360)).add ((hp.pow 3).mul_left 1140)).add ((hp.pow 4).mul_left 3536)
    have hu := hv.dvd_iff (dvd_refl _)
    have hq := hu.mp (show 3∣U by rw [←he];exact dvd_mul_of_dvd_left (by decide) _)
    omega
  have hl : U < 27*Z := by
    by_contra! hle
    exact hne (hr.eq_of_lt_of_lt (by omega) hlt)
  have := hr.symm.add_le_of_lt hl
  have hu : 0<U := by unfold U;positivity
  omega

end Stage108
