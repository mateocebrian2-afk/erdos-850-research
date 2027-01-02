import HeightThree108

/-! Order 7 of the auxiliary quadratic expansion. -/
namespace Stage108
set_option maxHeartbeats 6000000

theorem order7Three108 {M Z a : ℕ} (hm : 99370≤M) (h3 : M%3=1) (hz : M∣Z)
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2) (ha : M^7∣a) :
    M^7 < 81*Z := by
  let U := 324*M+1080*M^2+3420*M^3+10608*M^4+32564*M^5+99368*M^6
  have hcp : M.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hd : M.Coprime (3*81) := by
    exact hcp.pow_right 5
  have hU : M∣U := by
    exact ⟨324+1080*M+3420*M^2+10608*M^3+32564*M^4+99368*M^5,by unfold U;ring⟩
  have hr : 81*Z ≡ U [MOD M^7] := by
    apply certificateThree108 (V:=119982600*M+63272064*M^2+105603344*M^3+204999904*M^4+438384944*M^5+999244608*M^6) (W:=73403172+88865994816*M^7) hz hU hd h ha
    have hh : (3*M-1)^2+6*M=9*M^2+1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤M by omega)
      rw [show 3*(1+k)-1=2+3*k by omega]
      ring
    have hf := congrArg (· * U^2) hh
    unfold evalThree108
    unfold U at hf ⊢
    linarith only [hf]
  have hlt : U<M^7 := by
    unfold U
    linarith only [hm,Nat.mul_le_mul_right (M^1) hm,Nat.mul_le_mul_right (M^2) hm,Nat.mul_le_mul_right (M^3) hm,Nat.mul_le_mul_right (M^4) hm,Nat.mul_le_mul_right (M^5) hm,Nat.mul_le_mul_right (M^6) hm,
      show 0≤M^1 by positivity,show 0≤M^2 by positivity,show 0≤M^3 by positivity,show 0≤M^4 by positivity,show 0≤M^5 by positivity,show 0≤M^6 by positivity]
  have hne : 81*Z≠U := by
    intro he
    have hp : M ≡ 1 [MOD 3] := h3
    have hv : U ≡ 147364 [MOD 3] := by
      unfold U
      exact (((((hp.mul_left 324).add ((hp.pow 2).mul_left 1080)).add ((hp.pow 3).mul_left 3420)).add ((hp.pow 4).mul_left 10608)).add ((hp.pow 5).mul_left 32564)).add ((hp.pow 6).mul_left 99368)
    have hu := hv.dvd_iff (dvd_refl _)
    have hq := hu.mp (show 3∣U by rw [←he];exact dvd_mul_of_dvd_left (by decide) _)
    omega
  have hl : U < 81*Z := by
    by_contra! hle
    exact hne (hr.eq_of_lt_of_lt (by omega) hlt)
  have := hr.symm.add_le_of_lt hl
  have hu : 0<U := by unfold U;positivity
  omega

end Stage108
