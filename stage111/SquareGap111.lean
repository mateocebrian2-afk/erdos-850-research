import PeriodThree110
import CommonFixed107

/-! A short gap between the endpoint square roots forces the step to be 8.
Together with the quartic obstruction this gives coprime endpoint exponents. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2600000


theorem squareGap111 {x t a c : ℕ} (hx : 6≤x) (ht : 8<t) (htx : t≤2*(x+1))
    (ha : 2*a^2=2+t*(x+1)*(x+2)) (hc : 2*c^2=2+t*(x+1)*x) : False := by
  have ht0 : 0<t := by omega
  have hca : c<a := by
    by_contra! h
    linarith only [ha,hc,Nat.pow_le_pow_left h 2,show 0<t*(x+1) by positivity]
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hca.le
  let z := c+w+c
  let X := x+1
  have hwz : w*z=t*X := by unfold z X; linarith only [ha,hc]
  have hsum : z*z+w^2=4+2*t*X^2 := by unfold z X; linarith only [ha,hc]
  have hsmall : w^2≤t := by
    by_contra! h
    have hz1 : t*X^2≤z*z := by
      have hw : w≤z := by unfold z;omega
      linarith only [Nat.pow_le_pow_left hw 2,hsum]
    have hh := Nat.mul_lt_mul_of_pos_right h (by unfold X; positivity : 0<t*X^2)
    linarith only [hh,Nat.mul_le_mul_left (w^2) hz1,congrArg (fun n : ℕ => n^2) hwz]
  have hx0 : 0<X := by unfold X;omega
  have hz : 2*X<z := by
    by_contra! h
    change t≤2*X at htx
    linarith only [hsum,hsmall,htx,Nat.mul_le_mul_right (X^2) ht.le,
      Nat.pow_le_pow_left h 2,show X≤X^2 by nlinarith only [hx0]]
  have hh : z*z+w^2=4+2*w*X*z := by
    linarith only [hsum,congrArg (fun n : ℕ => n*X) hwz]
  change t≤2*X at htx
  have hz4 : 4<z := by unfold X at hz;omega
  have he : z=2*w*X := by
    rcases lt_trichotomy z (2*w*X) with h|h|h
    · linarith only [hh,Nat.mul_le_mul_right z h,hsmall,htx,hz]
    · exact h
    linarith only [hh,Nat.mul_le_mul_right z h,hz4,show 0≤w^2 by omega]
  have hw : w^2=4 := by linarith only [hh,congrArg (fun n : ℕ => n*z) he]
  have he8 : t*X=8*X := by rw [←hwz,he];linarith only [congrArg (fun n : ℕ => n*X) hw]
  exact ht.ne (Nat.eq_of_mul_eq_mul_right hx0 he8).symm

theorem coprimeGap111 {x t q r a c : ℕ} (hx : 6≤x) (ht : 8<t) (htx : t≤2*(x+1))
    (hap : 0<a) (ha : 2*q^a=2+t*(x+1)*(x+2))
    (hc : 2*r^c=2+t*(x+1)*x) : Nat.Coprime a c := by
  let g := a.gcd c
  have hg : 0<g := Nat.gcd_pos_of_pos_left c hap
  change g=1
  by_contra h
  have hqa : 2*(q^(a/g))^g=2+t*(x+1)*(x+2) := by
    rw [←pow_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left a c)];exact ha
  have hrc : 2*(r^(c/g))^g=2+t*(x+1)*x := by
    rw [←pow_mul,Nat.div_mul_cancel (Nat.gcd_dvd_right a c)];exact hc
  by_cases h2 : g=2
  · rw [h2] at hqa hrc
    exact squareGap111 hx ht htx hqa hrc
  rw [mul_right_comm t] at hrc
  have h4 := quarticFixed107 hx (by omega : 0<t) (by omega : 3≤g) hqa hrc
  have h1 : 2≤(x-1)*x := by nlinarith only [hx,show 1≤x-1 by omega]
  have h2' : 2≤(x-1)*x*(x+2) := by nlinarith only [h1,hx]
  nlinarith only [h4,htx,h2']

end Stage111
