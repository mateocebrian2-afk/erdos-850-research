import MainThree112

/-! Simultaneous compression of the central quotient and its complementary
cubic quotient. In particular neither endpoint can be monotone on this branch. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

private theorem smallSquareSlow113 {X s d n z : ℕ} (hX : 0<X) (hs : 0<s)
    (hz : 0<z) (hz2 : z≤2*d) (hn : 2*s*X<n) (he : d^2*n≤s*X^2)
    (hdiv : n∣s*z^2) : False := by
  have h1 := Nat.le_of_dvd (by positivity : 0<s*z^2) hdiv
  have h2 : n≤4*s*d^2 := by
    have := Nat.mul_le_mul_left s (Nat.pow_le_pow_left hz2 2)
    linarith only [h1,this]
  have h3 := Nat.mul_le_mul_right n h2
  have h4 := Nat.mul_le_mul_left (4*s) he
  have h5 := Nat.mul_lt_mul_of_pos_left hn (show 0<2*s*X by positivity)
  have h6 := Nat.mul_lt_mul_of_pos_right hn (show 0<n by omega)
  linarith only [h3,h4,h5,h6]

private theorem residueSlow113 {n z t s : ℕ} (hz : z+t=n ∨ z+n=t)
    (ht : n∣s*t^2) : n∣s*z^2 := by
  rcases hz with h|h
  · have h1 : n∣s*z^2+s*(2*z*t) := by
      apply (Nat.dvd_add_left ht).mp
      rw [show s*z^2+s*(2*z*t)+s*t^2=s*(z+t)^2 by ring,h]
      exact dvd_mul_of_dvd_right (dvd_pow (dvd_refl n) (by decide)) _
    have h2 : n∣s*z^2+s*z*t := by
      rw [show s*z^2+s*z*t=s*z*(z+t) by ring,h]
      exact dvd_mul_left _ _
    have h3 := Nat.dvd_sub h1 h2
    rw [show s*z^2+s*(2*z*t)=s*z^2+s*z*t+s*z*t by ring,Nat.add_sub_cancel_left] at h3
    exact (Nat.dvd_add_left h3).mp h2
  rw [←h,show s*(z+n)^2=s*z^2+s*(2*z+n)*n by ring] at ht
  exact (Nat.dvd_add_left (dvd_mul_left _ _)).mp ht

theorem boundSlow113 {X b B A s n d k : ℕ} (hX : 1<X) (hs : 0<s) (hd : 0<d)
    (hn : d<n) (hA : 0<A) (hb : b+1=X ∨ X+1=b) (eb : b=A*B)
    (hB : B∣n-d) (hk : k*n=s*d*X^2) (he : d^2*n≤s*X^2)
    (hdv : n∣s*X^2) : min k n≤2*s*A*X := by
  by_contra! h
  have hkn := lt_min_iff.mp h
  obtain ⟨w,hw⟩ := hB
  have hwb : A*n=A*d+w*b := by
    rw [show n=d+B*w by omega,eb];ring
  have han : 2*(A*n)≤d*X := by
    have h1 := Nat.mul_le_mul_right n hkn.1.le
    have h2 : 2*(A*n)≤d*X := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<s*X by positivity)
      linarith only [h1,hk]
    exact h2
  have hwlt : w<d := by
    by_contra! hwd
    have h1 := Nat.mul_le_mul hwd (show X≤2*b by omega)
    have h2 : 0<A*d := by positivity
    linarith only [hwb,han,h1,h2]
  have hdiv : A*n∣(A*s)*(w*X)^2 := by
    rw [mul_assoc]
    exact Nat.mul_dvd_mul_left _ (by rw [show s*(w*X)^2=w^2*(s*X^2) by ring];exact dvd_mul_of_dvd_right hdv _)
  have had : d≤A*d := Nat.le_mul_of_pos_left d hA
  obtain ⟨z,hz,hz2,hev⟩ : ∃ z : ℕ, 0<z ∧ z≤2*(A*d) ∧ (z+w*X=A*n ∨ z+A*n=w*X) := by
    rcases hb with hh|hh
    · refine ⟨A*d-w,by omega,by omega,Or.inl ?_⟩
      rw [←hh,mul_add,mul_one];omega
    refine ⟨A*d+w,by omega,by omega,Or.inl ?_⟩
    rw [←hh,mul_add,mul_one] at hwb
    omega
  have hdv' := residueSlow113 hev hdiv
  rw [mul_assoc] at hdv'
  exact smallSquareSlow113 (show 0<A*X by positivity) hs hz hz2
    (by linarith only [hkn.2])
    (by linarith only [Nat.mul_le_mul_left (A^2) he])
    (Nat.dvd_of_mul_dvd_mul_left hA hdv')

end Stage113
