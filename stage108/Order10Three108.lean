import HeightThree108

/-! Order 10 of the auxiliary quadratic expansion. -/
namespace Stage108
set_option maxHeartbeats 6000000

theorem order10Three108 {M Z a : ℕ} (hm : 224532838≤M) (h3 : M%3=1) (hz : M∣Z)
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2) (ha : M^10∣a) :
    M^10 < 6561*Z := by
  let U := 26244*M+87480*M^2+277020*M^3+859248*M^4+2637684*M^5+8048808*M^6+24467724*M^7+74188512*M^8+224532836*M^9
  have hcp : M.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hd : M.Coprime (3*6561) := by
    exact hcp.pow_right 9
  have hU : M∣U := by
    exact ⟨26244+87480*M+277020*M^2+859248*M^3+2637684*M^4+8048808*M^5+24467724*M^6+74188512*M^7+224532836*M^8,by unfold U;ring⟩
  have hr : 6561*Z ≡ U [MOD M^10] := by
    apply certificateThree108 (V:=22005690621660*M+11626691564592*M^2+19349840623680*M^3+37422486638928*M^4+79712184097440*M^5+181009132208496*M^6+429764402476800*M^7+1054137435255440*M^8+2650340689576800*M^9) (W:=13357332309960+453734949979826064*M^10) hz hU hd h ha
    have hh : (3*M-1)^2+6*M=9*M^2+1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤M by omega)
      rw [show 3*(1+k)-1=2+3*k by omega]
      ring
    have hf := congrArg (· * U^2) hh
    unfold evalThree108
    unfold U at hf ⊢
    linarith only [hf]
  have hlt : U<M^10 := by
    unfold U
    linarith only [hm,Nat.mul_le_mul_right (M^1) hm,Nat.mul_le_mul_right (M^2) hm,Nat.mul_le_mul_right (M^3) hm,Nat.mul_le_mul_right (M^4) hm,Nat.mul_le_mul_right (M^5) hm,Nat.mul_le_mul_right (M^6) hm,Nat.mul_le_mul_right (M^7) hm,Nat.mul_le_mul_right (M^8) hm,Nat.mul_le_mul_right (M^9) hm,
      show 0≤M^1 by positivity,show 0≤M^2 by positivity,show 0≤M^3 by positivity,show 0≤M^4 by positivity,show 0≤M^5 by positivity,show 0≤M^6 by positivity,show 0≤M^7 by positivity,show 0≤M^8 by positivity,show 0≤M^9 by positivity]
  have hne : 6561*Z≠U := by
    intro he
    have hp : M ≡ 1 [MOD 3] := h3
    have hv : U ≡ 335125556 [MOD 3] := by
      unfold U
      exact ((((((((hp.mul_left 26244).add ((hp.pow 2).mul_left 87480)).add ((hp.pow 3).mul_left 277020)).add ((hp.pow 4).mul_left 859248)).add ((hp.pow 5).mul_left 2637684)).add ((hp.pow 6).mul_left 8048808)).add ((hp.pow 7).mul_left 24467724)).add ((hp.pow 8).mul_left 74188512)).add ((hp.pow 9).mul_left 224532836)
    have hu := hv.dvd_iff (dvd_refl _)
    have hq := hu.mp (show 3∣U by rw [←he];exact dvd_mul_of_dvd_left (by decide) _)
    omega
  have hl : U < 6561*Z := by
    by_contra! hle
    exact hne (hr.eq_of_lt_of_lt (by omega) hlt)
  have := hr.symm.add_le_of_lt hl
  have hu : 0<U := by unfold U;positivity
  omega

end Stage108
