import CommonFixed107

/-! No common perfect powers of degree at least three for both
endpoint multipliers when the shifted step divides their product. -/
namespace Stage107
set_option maxHeartbeats 1500000

theorem productFixed107 {x t a c : ℕ} (hx : 6≤x)
    (ha : 2*a=2+t*(x+1)*(x+2)) (hc : 2*c=2+t*x*(x+1))
    (hd : t+1∣a*c) : t+1∣(x-1)*x*(x+2)*(x+3) := by
  have h1 : 2*a ≡ t*(x*(x+3)) [MOD t+1] := by
    rw [ha,show 2+t*(x+1)*(x+2)=2*(t+1)+t*(x*(x+3)) by ring]
    simpa only [zero_add] using (dvd_mul_left (t+1) 2).modEq_zero_nat.add_right (t*(x*(x+3)))
  have h2 : 2*c ≡ t*((x-1)*(x+2)) [MOD t+1] := by
    have hh : x-1+1=x := by omega
    rw [hc,show 2+t*x*(x+1)=2*(t+1)+t*((x-1)*(x+2)) by
      linarith only [congrArg (t*(x+2)* ·) hh]]
    simpa only [zero_add] using (dvd_mul_left (t+1) 2).modEq_zero_nat.add_right (t*((x-1)*(x+2)))
  have h3 := ((h1.mul h2).dvd_iff (dvd_refl _)).mp (show t+1∣2*a*(2*c) by
    rw [show 2*a*(2*c)=4*(a*c) by ring];exact dvd_mul_of_dvd_right hd _)
  rw [show t*(x*(x+3))*(t*((x-1)*(x+2)))=t^2*((x-1)*x*(x+2)*(x+3)) by ring] at h3
  exact ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right t)).symm.pow_right 2).dvd_of_dvd_mul_left h3

theorem obstructionFixed107 {x t a c h : ℕ} (hx : 6≤x) (ht : 0<t)
    (he : 3≤h) (ha : 2*a^h=2+t*(x+1)*(x+2)) (hc : 2*c^h=2+t*x*(x+1)) :
    ¬ t+1∣a^h*c^h := by
  intro hd
  have h1 := quarticFixed107 hx ht he ha hc
  have hp : 0<x-1 := by omega
  have := Nat.le_of_dvd (by positivity) (productFixed107 hx ha hc hd)
  omega

end Stage107
