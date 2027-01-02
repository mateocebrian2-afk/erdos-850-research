import PeriodFixed107
import ObstructionFixed107

/-! Even with composite coprime bases for the endpoint multipliers,
the shifted step cannot be a product of positive powers of those bases. -/
namespace Stage107
set_option maxHeartbeats 1500000

private theorem unitCompFixed107 {a t d : ℕ} (he : 2*a=2+t*d*(d+1)) :
    a ≡ 1 [MOD t] := by
  obtain ⟨k,hk⟩ : 2∣d*(d+1) := by
    rcases (show 2∣d ∨ 2∣d+1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right h _
  have hh : a=t*k+1 := by linarith only [he,congrArg (t * ·) hk]
  rw [hh]
  simpa only [zero_add] using (dvd_mul_right t k).modEq_zero_nat.add_right 1

theorem compositeFixed107 {x t p r a b u v : ℕ} (hx : 6≤x) (ht : 0<t)
    (hp : 1<p) (hr : 1<r) (hne : p.Coprime r)
    (hl : 2*p^u=2+t*(x+1)*(x+2)) (hj : 2*r^v=2+t*x*(x+1))
    (ha : 0<a) (hb : 0<b) (he : t+1=p^a*r^b) : False := by
  have hu : 0<u := by
    by_contra! h
    rw [show u=0 by omega,pow_zero] at hl
    have := show 0<t*(x+1)*(x+2) by positivity
    omega
  have hl' : (p^a)^u ≡ 1 [MOD t] := by
    rw [←pow_mul,mul_comm a,pow_mul]
    simpa only [one_pow] using (unitCompFixed107 (d:=x+1) hl).pow a
  have hj' : (r^b)^v ≡ 1 [MOD t] := by
    rw [←pow_mul,mul_comm b,pow_mul]
    simpa only [one_pow] using (unitCompFixed107 hj).pow b

  have hc := (hne.pow_left a).pow_right b
  have hh := commonPeriodFixed107 (Nat.one_lt_pow ha.ne' hp)
    (Nat.one_lt_pow hb.ne' hr) hc he hu hl' hj'
  have hu' : a≤u := by
    by_contra! h
    have hh' := Nat.pow_lt_pow_right hp h
    have hv := Nat.le_of_dvd (show 0<t+1 by omega)
      (show p^a∣t+1 by rw [he]; exact dvd_mul_right _ _)
    have hh'' := Nat.mul_le_mul_right (x+2) (Nat.mul_le_mul_left t (show 1≤x+1 by omega))
    nlinarith
  have hv' : b≤v := by
    by_contra! h
    have hh' := Nat.pow_lt_pow_right hr h
    have hv := Nat.le_of_dvd (show 0<t+1 by omega)
      (show r^b∣t+1 by rw [he]; exact dvd_mul_left _ _)
    have hh'' := Nat.mul_le_mul_right (x+1) (Nat.mul_le_mul_left t (show 1≤x by omega))
    nlinarith
  have hd : t+1∣p^u*r^v := by
    rw [he]
    exact mul_dvd_mul (pow_dvd_pow p hu') (pow_dvd_pow r hv')
  obtain ⟨s,hs⟩ := Nat.gcd_dvd_left u v
  obtain ⟨j,hj'⟩ := Nat.gcd_dvd_right u v
  apply obstructionFixed107 (a:=p^s) (c:=r^j) (h:=u.gcd v) hx ht (by omega)
  · rw [←pow_mul,mul_comm s,←hs]
    exact hl
  · rw [←pow_mul,mul_comm j,←hj']
    exact hj
  rw [←pow_mul,←pow_mul,mul_comm s,mul_comm j,←hs,←hj']
  exact hd

end Stage107
