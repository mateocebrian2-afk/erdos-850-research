import HeightThree108

/-! Order 8 of the auxiliary quadratic expansion. -/
namespace Stage108
set_option maxHeartbeats 6000000

theorem order8Three108 {M Z a : ℕ} (hm : 906214≤M) (h3 : M%3=1) (hz : M∣Z)
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2) (ha : M^8∣a) :
    M^8 < 243*Z := by
  let U := 972*M+3240*M^2+10260*M^3+31824*M^4+97692*M^5+298104*M^6+906212*M^7
  have hcp : M.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hd : M.Coprime (3*243) := by
    exact hcp.pow_right 6
  have hU : M∣U := by
    exact ⟨972+3240*M+10260*M^2+31824*M^3+97692*M^4+298104*M^5+906212*M^6,by unfold U;ring⟩
  have hr : 243*Z ≡ U [MOD M^8] := by
    apply certificateThree108 (V:=3285365940*M+1733397264*M^2+2888955360*M^3+5598395184*M^4+11951077440*M^5+27196993616*M^6+64703536800*M^7) (W:=2003089824+7390981700496*M^8) hz hU hd h ha
    have hh : (3*M-1)^2+6*M=9*M^2+1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤M by omega)
      rw [show 3*(1+k)-1=2+3*k by omega]
      ring
    have hf := congrArg (· * U^2) hh
    unfold evalThree108
    unfold U at hf ⊢
    linarith only [hf]
  have hlt : U<M^8 := by
    unfold U
    linarith only [hm,Nat.mul_le_mul_right (M^1) hm,Nat.mul_le_mul_right (M^2) hm,Nat.mul_le_mul_right (M^3) hm,Nat.mul_le_mul_right (M^4) hm,Nat.mul_le_mul_right (M^5) hm,Nat.mul_le_mul_right (M^6) hm,Nat.mul_le_mul_right (M^7) hm,
      show 0≤M^1 by positivity,show 0≤M^2 by positivity,show 0≤M^3 by positivity,show 0≤M^4 by positivity,show 0≤M^5 by positivity,show 0≤M^6 by positivity,show 0≤M^7 by positivity]
  have hne : 243*Z≠U := by
    intro he
    have hp : M ≡ 1 [MOD 3] := h3
    have hv : U ≡ 1348304 [MOD 3] := by
      unfold U
      exact ((((((hp.mul_left 972).add ((hp.pow 2).mul_left 3240)).add ((hp.pow 3).mul_left 10260)).add ((hp.pow 4).mul_left 31824)).add ((hp.pow 5).mul_left 97692)).add ((hp.pow 6).mul_left 298104)).add ((hp.pow 7).mul_left 906212)
    have hu := hv.dvd_iff (dvd_refl _)
    have hq := hu.mp (show 3∣U by rw [←he];exact dvd_mul_of_dvd_left (by decide) _)
    omega
  have hl : U < 243*Z := by
    by_contra! hle
    exact hne (hr.eq_of_lt_of_lt (by omega) hlt)
  have := hr.symm.add_le_of_lt hl
  have hu : 0<U := by unfold U;positivity
  omega

end Stage108
