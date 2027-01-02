import PeriodThree110

/-! A gap principle at the exceptional prime. A congruence of the two
central coefficients transfers to the endpoint exponents, with an explicit
loss of exactly two copies of the central valuation in the modulus. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2400000

private theorem unitVal111 {n : ℕ} (h : ¬3∣n) (j : ℕ) :
    Nat.gcd (3^j) n = 1 :=
  ((Nat.prime_three.coprime_iff_not_dvd.mpr h).pow_left j)

theorem centerVal111 {X Y t w k r : ℕ}
    (ht : ¬3∣t) (hh : t*X^2+2 ≡ t*Y^2+2 [MOD 3^(2*w+k)])
    (hs : X+Y=3^w*r) (hr : ¬3∣r) :
    X ≡ Y [MOD 3^(w+k)] := by
  have hh' := Nat.ModEq.add_right_cancel' 2 hh
  have hxy := Nat.ModEq.cancel_left_of_coprime (unitVal111 ht _)
    hh'
  have heq : (X+Y)*X ≡ (X+Y)*Y [MOD 3^(2*w+k)] := by
    rw [show (X+Y)*X=X^2+X*Y by ring, show (X+Y)*Y=Y^2+X*Y by ring]
    exact hxy.add_right _
  rw [hs,mul_assoc,mul_assoc,show 2*w+k=w+(w+k) by omega,pow_add 3 w] at heq
  exact Nat.ModEq.cancel_left_of_coprime (unitVal111 hr _)
    (Nat.ModEq.mul_left_cancel' (by positivity) heq)

theorem exponentVal111 {X A a b t z w k : ℕ}
    (ha : 1<A) (hw : 0<w) (hx : X=3^w*z) (hz : ¬3∣z)
    (ht : ¬3∣t) (he : 2*A=2+t*X*(X+1))
    (hcon : A^a ≡ A^b [MOD 3^(w+k)]) (hab : a<b) :
    3^k ∣ b-a := by
  have hx3 : 3∣X := hx.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ hw.ne') _
  have hx1 : ¬3∣X+1 := by omega
  have he' : 2*(A-1)=3^w*(t*z*(X+1)) := by
    rw [show 2*(A-1)=t*X*(X+1) by omega,hx]
    ring
  have ha3 : 3∣A-1 := by
    have hh : 3∣t*X*(X+1) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx3 t) _
    omega
  rw [show A^b=A^a*A^(b-a) by rw [←pow_add,Nat.add_sub_of_le hab.le]] at hcon
  have hu : ¬3∣A := by omega
  have hcon'' : 1 ≡ A^(b-a) [MOD 3^(w+k)] :=
    Nat.ModEq.cancel_left_of_coprime
      (show Nat.gcd (3^(w+k)) (A^a)=1 from
        ((Nat.prime_three.coprime_iff_not_dvd.mpr hu).pow_left _).pow_right _)
      (by rw [mul_one];exact hcon)
  have hd := (Nat.modEq_iff_dvd' (Nat.one_lt_pow (by omega : b-a≠0) ha).le).mp hcon''
  have hl := liftThree109 (by positivity) ha (by omega : 0<b-a) (by
    intro p hp h
    rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)]
    exact ha3) (by
    intro h
    exact False.elim ((by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h))) hd
  rw [pow_add,mul_left_comm,←mul_assoc 2,he',mul_assoc] at hl
  have hu' : ¬3∣t*z*(X+1) := by
    simp only [Nat.prime_three.dvd_mul,ht,hz,hx1,or_self,not_false_eq_true]
  exact ((Nat.prime_three.coprime_iff_not_dvd.mpr hu').pow_left k).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by positivity) hl)

/-- The trial uses only t and a power q^j, and does not have to come
from a second solution. The orientation condition compares one base-3 digit. -/
theorem trialVal111 {X A B t w k z q a Y r j : ℕ}
    (ha : 1<A) (hw : 0<w) (hx : X=3^w*z) (hz : ¬3∣z) (ht : ¬3∣t)
    (he : 2*A=2+t*X*(X+1)) (hb : 2*B+t=t*X^2+2) (hq : A=q^a)
    (hdiv : 3^(2*w+k)∣B)
    (hy : t*Y^2+2 ≡ t [MOD 3^(2*w+k)])
    (hj : 2*q^j ≡ t+t*Y [MOD 3^(w+k)])
    (hs : X+Y=3^w*r) (hr : ¬3∣r) :
    a ≡ j [MOD 3^k] := by
  have hc : 2*B+t ≡ t [MOD 3^(2*w+k)] := by
    simpa only [zero_add] using (dvd_mul_of_dvd_right hdiv 2).modEq_zero_nat.add_right t
  have hxy := centerVal111 ht (show t*X^2+2 ≡ t*Y^2+2 [MOD 3^(2*w+k)]
    by rw [←hb];exact hc.trans hy.symm) hs hr
  have hA : 2*A = 2*B+t+t*X := by linarith only [he,hb]
  have hc' := hc.of_dvd (pow_dvd_pow 3 (by omega : w+k≤2*w+k))
  have heq : A ≡ q^j [MOD 3^(w+k)] := by
    apply Nat.ModEq.cancel_left_of_coprime (unitVal111 (by decide : ¬3∣2) _)
    rw [hA]
    exact (hc'.add (hxy.mul_left t)).trans hj.symm
  have hp := heq.pow a
  rw [←pow_mul,mul_comm j a,pow_mul,←hq] at hp
  rcases lt_trichotomy a j with h|h|h
  · exact (Nat.modEq_iff_dvd' h.le).mpr (exponentVal111 ha hw hx hz ht he hp h)
  · rw [h]
  exact ((Nat.modEq_iff_dvd' h.le).mpr (exponentVal111 ha hw hx hz ht he hp.symm h)).symm

/-- A distinct trial in the box gives an effective upper bound on v₃(B). -/
theorem boundVal111 {X A B t w k z q a Y r j : ℕ}
    (ha : 1<A) (hw : 0<w) (hx : X=3^w*z) (hz : ¬3∣z) (ht : ¬3∣t)
    (he : 2*A=2+t*X*(X+1)) (hb : 2*B+t=t*X^2+2) (hq : A=q^a)
    (hy : t*Y^2+2 ≡ t [MOD 3^(2*w+k)])
    (hj : 2*q^j ≡ t+t*Y [MOD 3^(w+k)])
    (hs : X+Y=3^w*r) (hr : ¬3∣r)
    (hja : j≠a) (ha' : a<3^k) (hj' : j<3^k) :
    ¬3^(2*w+k)∣B := by
  intro hd
  have hh := trialVal111 ha hw hx hz ht he hb hq hd hy hj hs hr
  unfold Nat.ModEq at hh
  rw [Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hj'] at hh
  exact hja hh.symm
end Stage111
