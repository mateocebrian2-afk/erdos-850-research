import HeightThree108

/-! The initial strict height bound for the small moduli. -/
namespace Stage108
set_option maxHeartbeats 6500000
set_option maxRecDepth 10000

private def smallThree (M x : ℕ) : Bool :=
  let Z := x*(x+2)
  !(3*Z%M^3 == (12*M+40*M^2)%M^3 && 3*Z < 12*M+40*M^2+2*M^3 &&
    3∣x+1 && (M^4 ≥ 8*(2+(3*M-1)*x*(x+1)) ||
    ((2+(3*M-1)*(x+1)*(x+2))*(2+(3*M-1)*x*(x+1)))%M^4 == 0))

theorem allHeightThree108 {M x A C : ℕ} (hm : 10≤M) (h3 : M%3=1) (hx : 6≤x)
    (hx3 : 3∣x+1) (hz : M∣x*(x+2))
    (ha : 2*A=2+(3*M-1)*(x+1)*(x+2)) (hc : 2*C=2+(3*M-1)*x*(x+1))
    (hd : M^3∣A*C) (hf : M^4 < 2^4*C → M^4∣A*C) :
    12*M+40*M^2+2*M^3≤3*(x*(x+2)) := by
  have he := equationThree108 (by omega) ha hc
  by_cases hm' : 41≤M
  · exact heightThree108 hm' h3 hz he hd
  have hr := residueThree108 (by omega) h3 hz he hd
  by_contra! h
  have hlim : x<254 := by
    have h1 := Nat.pow_le_pow_left (show M≤40 by omega) 2
    have h2 := Nat.pow_le_pow_left (show M≤40 by omega) 3
    by_contra! hx'
    have h3' := Nat.mul_le_mul hx' (show 256≤x+2 by omega)
    omega
  have htest : ∀ i : Fin 41, 10 ≤ i.val → i.val%3=1 →
      ∀ j : Fin 254, 6 ≤ j.val → smallThree i.val j.val = true := by decide
  have ht := htest ⟨M,by omega⟩ hm h3 ⟨x,hlim⟩ hx
  unfold smallThree at ht
  dsimp only at ht
  unfold Nat.ModEq at hr
  rw [←ha,←hc,show 2*A*(2*C)=4*(A*C) by ring] at ht
  by_cases h4 : M^4<2^4*C
  · have hh := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (hf h4) 4)
    simp [hr,h,hx3,hh] at ht
  simp [hr,h,hx3,show M^4≥8*(2*C) by omega] at ht
end Stage108
