import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic
namespace Stage65
set_option maxHeartbeats 0

/-- The normalized mixed identity, with no right equation assumed. -/
theorem mixed65 (p a b c d B D J : Nat)
    (hJ : J+c*B=a*D) (hrel : d*B=b*D) :
    2^J*(2^c*p^d)^B=(2^a*p^b)^D := by
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←mul_assoc,←pow_add,hJ,hrel]

/-- At every odd prime l dividing Y+1, the determinant difference
    has exactly v_l(Y+1)+v_l(B). This is an equality, not merely a
    lower valuation bound, and requires no right equation. -/
theorem evenPowerVal65 (l Y B : Nat) (hl : l.Prime) (hl3 : 3≤l)
    (hY : 1<Y) (hB : 0<B) (hBe : 2∣B) (hdiv : l∣Y+1) :
    padicValNat l (Y^B-1)=padicValNat l (Y+1)+padicValNat l B := by
  letI : Fact l.Prime := ⟨hl⟩
  obtain ⟨k,hk⟩ := hBe
  have hk0 : 0<k := by omega
  have hnY : ¬l∣Y := by
    intro H
    exact hl.not_dvd_one ((Nat.dvd_add_iff_right H).mpr hdiv)
  have hnYm : ¬l∣Y-1 := by
    intro H
    have H2 : l∣(Y+1)-(Y-1) := Nat.dvd_sub hdiv H
    have h2 : (Y+1)-(Y-1)=2 := by omega
    rw [h2] at H2
    exact (by omega : ¬l≤2) (Nat.le_of_dvd (by decide : 0<2) H2)
  have he : Y^2-1=(Y+1)*(Y-1) := by
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (show 1≤Y^2 by exact Nat.succ_le_iff.mpr (by positivity)),
      Nat.cast_sub (by omega : 1≤Y)]
    ring
  have hdiv2 : l∣Y^2-1 := by rw [he]; exact dvd_mul_of_dvd_left hdiv _
  have hnY2 : ¬l∣Y^2 := fun H => hnY (hl.dvd_of_dvd_pow H)
  have hy2 : 1<Y^2 := Nat.one_lt_pow (by decide : 2≠0) hY
  have H := padicValNat.pow_sub_pow (hl.odd_of_ne_two (by omega))
    hy2 hdiv2 hnY2 hk0.ne'
  rw [one_pow,he,padicValNat.mul (by positivity : Y+1≠0) (by omega : Y-1≠0),
    padicValNat.eq_zero_of_not_dvd hnYm,add_zero] at H
  have hBv : padicValNat l B=padicValNat l k := by
    rw [hk,padicValNat.mul (by decide : 2≠0) hk0.ne',
      padicValNat.eq_zero_of_not_dvd (fun h => (by omega : ¬l≤2) (Nat.le_of_dvd (by decide : 0<2) h)),zero_add]
  rw [hBv,hk,pow_mul]
  exact H

theorem deltaIdentity65 (X Y B D J : Nat) (hY : 1<Y) (hB : 0<B)
    (h : 2^J*Y^B=X^D) :
    0<X^D-2^J ∧ X^D-2^J=2^J*(Y^B-1) := by
  have H : 1<Y^B := Nat.one_lt_pow hB.ne' hY
  have hlt : 2^J<X^D := by
    have hh := Nat.mul_lt_mul_of_pos_left H (show 0<2^J by positivity)
    rw [mul_one,h] at hh
    exact hh
  refine ⟨Nat.sub_pos_of_lt hlt,?_⟩
  rw [←h,Nat.mul_sub_one]

theorem deltaVal65 (l X Y B D J : Nat)
    (hl : l.Prime) (hl3 : 3≤l) (hY : 1<Y) (hB : 0<B) (hBe : 2∣B)
    (hdiv : l∣Y+1) (hm : 2^J*Y^B=X^D) :
    padicValNat l (X^D-2^J)=padicValNat l (Y+1)+padicValNat l B := by
  letI : Fact l.Prime := ⟨hl⟩
  have hBpow : 1<Y^B := Nat.one_lt_pow hB.ne' hY
  have hn : ¬l∣2^J := fun H => (by omega : ¬l≤2) (Nat.le_of_dvd (by decide : 0<2) (hl.dvd_of_dvd_pow H))
  rw [(deltaIdentity65 X Y B D J hY hB hm).2,
    padicValNat.mul (by positivity : 2^J≠0) (by omega : Y^B-1≠0),
    padicValNat.eq_zero_of_not_dvd hn,zero_add]
  exact evenPowerVal65 l Y B hl hl3 hY hB hBe hdiv

/-- The determinant alone recovers the exact q exponent and ternary
    exponent (after subtracting v_3(B)) for an actual solution. -/
theorem originalVals65 (p q a b c d t u B D J : Nat)
    (hp : 5≤p) (hq : q.Prime) (hq11 : 11≤q)
    (hB : 0<B) (hBe : 2∣B) (hBq : B<q) (hc : 3≤c)
    (ht : 0<t) (hu : 0<u)
    (hJ : J+c*B=a*D) (hrel : d*B=b*D)
    (hy : 2^c*p^d+1=3^t*q^u) :
    let Delta := (2^a*p^b)^D-2^J
    padicValNat q Delta=u ∧ padicValNat 3 Delta=t+padicValNat 3 B := by
  dsimp only
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hY : 1<2^c*p^d := by
    have H : 1<2^c := Nat.one_lt_pow (by omega : c≠0) (by decide)
    exact H.trans_le (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have hqdiv : q∣2^c*p^d+1 := by rw [hy]; exact dvd_mul_of_dvd_right (dvd_pow_self q hu.ne') _
  have h3div : 3∣2^c*p^d+1 := by rw [hy]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 ht.ne') _
  have H := mixed65 p a b c d B D J hJ hrel
  have Hq := deltaVal65 q (2^a*p^b) (2^c*p^d) B D J hq (by omega) hY hB hBe hqdiv H
  have H3 := deltaVal65 3 (2^a*p^b) (2^c*p^d) B D J Nat.prime_three (by decide) hY hB hBe h3div H
  have hnq3 : ¬q∣3^t := fun H => (by omega : ¬q≤3) (Nat.le_of_dvd (by decide : 0<3) (hq.dvd_of_dvd_pow H))
  have hn3q : ¬3∣q^u := by
    intro H
    rcases (Nat.dvd_prime hq).mp (Nat.prime_three.dvd_of_dvd_pow H) with H|H <;> omega
  have hnqB : ¬q∣B := fun H => (not_le_of_gt hBq) (Nat.le_of_dvd hB H)
  rw [hy,padicValNat.mul (by positivity : 3^t≠0) (by positivity : q^u≠0),
    padicValNat.eq_zero_of_not_dvd hnq3,padicValNat.prime_pow,zero_add,
    padicValNat.eq_zero_of_not_dvd hnqB,add_zero] at Hq
  rw [hy,padicValNat.mul (by positivity : 3^t≠0) (by positivity : q^u≠0),
    padicValNat.eq_zero_of_not_dvd hn3q,padicValNat.prime_pow,add_zero] at H3
  exact ⟨Hq,H3⟩

#print axioms Stage65.mixed65
#print axioms Stage65.evenPowerVal65
#print axioms Stage65.deltaVal65
#print axioms Stage65.originalVals65
end Stage65
