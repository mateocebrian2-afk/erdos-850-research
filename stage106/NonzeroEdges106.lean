import Gap95

/-! A nonvanishing relation between the two normalized fourth powers.
It uses only the divisibilities at the two endpoints. -/
namespace Stage106
set_option maxHeartbeats 2600000

private theorem multipleEdges106 {X K : ℕ} (hX : 7≤X)
    (he : 5*K*X^2+8*X=4*K^2*X+K) : False := by
  have hh : X∣K := by
    apply (Nat.dvd_add_right (dvd_mul_left X (4*K^2))).mp
    rw [←he]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self X (by decide : 2≠0)) _) (dvd_mul_left X 8)
  obtain ⟨m,hm⟩ := hh
  rw [hm] at he
  have h : 5*m*X^2+8=4*m^2*X^2+m := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<X)
    linarith only [he]
  by_cases hu : 2≤m
  · have h' : 5*m+1≤4*m^2 := by nlinarith
    nlinarith only [h,hX,hu,Nat.mul_le_mul_right (X^2) h',Nat.pow_le_pow_left hX 2]
  have hm' : m≤1 := by omega
  rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;> nlinarith

theorem nonzeroEdges106 {x y v z : ℕ} (hx : 6≤x) (hxy : x<y)
    (h0 : x∣y) (h2 : x+2∣y+2) (hv : y*v=x^4) (hz : (y+2)*z=(x+2)^4)
    (he : (x+2)*z=x*v+16*(x+1)) : False := by
  have ha : x∣y-x := Nat.dvd_sub h0 (dvd_refl _)
  have hb : x+2∣y-x := by
    rw [show y-x=y+2-(x+2) by omega]
    exact Nat.dvd_sub h2 (dvd_refl _)
  have hc : x*(x+2)∣2*(y-x) := by
    rw [←Nat.gcd_mul_lcm]
    exact mul_dvd_mul (show x.gcd (x+2)∣2 by rw [Nat.gcd_self_add_right]; exact Nat.gcd_dvd_right _ _)
      (Nat.lcm_dvd ha hb)
  obtain ⟨K,hK⟩ := hc
  have hy : 2*y=2*x+x*(x+2)*K := by omega
  have hh : y*(x+2)^5 = (y+2)*x^5 + 16*(x+1)*y*(y+2) := by
    linarith only [congrArg (fun n => y*(y+2)*n) he,
      congrArg (fun n => (y+2)*x*n) hv,congrArg (fun n => y*(x+2)*n) hz]
  have h' : 2*y*(x+2)^5 = (2*y+4)*x^5 + 8*(x+1)*(2*y)*(2*y+4) := by
    linarith only [hh]
  rw [hy] at h'
  apply multipleEdges106 (by omega : 7≤x+1) (K:=K)
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2*x^2*(x+2)^2)
  linarith only [h']

end Stage106
