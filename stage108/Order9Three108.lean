import HeightThree108

/-! Order 9 of the auxiliary quadratic expansion. -/
namespace Stage108
set_option maxHeartbeats 6000000

theorem order9Three108 {M Z a : ℕ} (hm : 8243170≤M) (h3 : M%3=1) (hz : M∣Z)
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2) (ha : M^9∣a) :
    M^9 < 729*Z := by
  let U := 2916*M+9720*M^2+30780*M^3+95472*M^4+293076*M^5+894312*M^6+2718636*M^7+8243168*M^8
  have hcp : M.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hd : M.Coprime (3*729) := by
    exact hcp.pow_right 7
  have hU : M∣U := by
    exact ⟨2916+9720*M+30780*M^2+95472*M^3+293076*M^4+894312*M^5+2718636*M^6+8243168*M^7,by unfold U;ring⟩
  have hr : 729*Z ≡ U [MOD M^9] := by
    apply certificateThree108 (V:=89714898864*M+47366889696*M^2+78873945264*M^3+152666312256*M^4+325490043600*M^5+739809312672*M^6+1758072278000*M^7+4315793038080*M^8) (W:=54561479148+611548368086016*M^9) hz hU hd h ha
    have hh : (3*M-1)^2+6*M=9*M^2+1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤M by omega)
      rw [show 3*(1+k)-1=2+3*k by omega]
      ring
    have hf := congrArg (· * U^2) hh
    unfold evalThree108
    unfold U at hf ⊢
    linarith only [hf]
  have hlt : U<M^9 := by
    unfold U
    linarith only [hm,Nat.mul_le_mul_right (M^1) hm,Nat.mul_le_mul_right (M^2) hm,Nat.mul_le_mul_right (M^3) hm,Nat.mul_le_mul_right (M^4) hm,Nat.mul_le_mul_right (M^5) hm,Nat.mul_le_mul_right (M^6) hm,Nat.mul_le_mul_right (M^7) hm,Nat.mul_le_mul_right (M^8) hm,
      show 0≤M^1 by positivity,show 0≤M^2 by positivity,show 0≤M^3 by positivity,show 0≤M^4 by positivity,show 0≤M^5 by positivity,show 0≤M^6 by positivity,show 0≤M^7 by positivity,show 0≤M^8 by positivity]
  have hne : 729*Z≠U := by
    intro he
    have hp : M ≡ 1 [MOD 3] := h3
    have hv : U ≡ 12288080 [MOD 3] := by
      unfold U
      exact (((((((hp.mul_left 2916).add ((hp.pow 2).mul_left 9720)).add ((hp.pow 3).mul_left 30780)).add ((hp.pow 4).mul_left 95472)).add ((hp.pow 5).mul_left 293076)).add ((hp.pow 6).mul_left 894312)).add ((hp.pow 7).mul_left 2718636)).add ((hp.pow 8).mul_left 8243168)
    have hu := hv.dvd_iff (dvd_refl _)
    have hq := hu.mp (show 3∣U by rw [←he];exact dvd_mul_of_dvd_left (by decide) _)
    omega
  have hl : U < 729*Z := by
    by_contra! hle
    exact hne (hr.eq_of_lt_of_lt (by omega) hlt)
  have := hr.symm.add_le_of_lt hl
  have hu : 0<U := by unfold U;positivity
  omega

end Stage108
