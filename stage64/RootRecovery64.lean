import RecoverShift63
import Mathlib.NumberTheory.Multiplicity
namespace Stage64
open Stage63
set_option maxHeartbeats 0

/-- Raising any principal unit to p increases its congruence depth. -/
theorem principalStep64 (p n z : Nat) (hn : 1≤n) (hz0 : 1≤z)
    (hz : z ≡ 1 [MOD p^n]) : z^p ≡ 1 [MOD p^(n+1)] := by
  obtain ⟨A,hA⟩ := (Nat.modEq_iff_dvd' hz0).mp hz.symm
  have he : z=1+p^n*A := by omega
  rw [he]
  have H := firstDigit63 (p^n) A p
  have hdiv : p^(n+1)∣(p^n)^2 := by
    rw [←pow_mul]
    exact pow_dvd_pow p (by omega)
  have H1 := H.of_dvd hdiv
  have he' : 1+p^n*(p*A)=1+p^(n+1)*A := by rw [pow_succ,mul_assoc]
  rw [he'] at H1
  exact H1.trans ((Nat.ModEq.refl 1).add ((dvd_mul_right _ _).modEq_zero_nat))

theorem principalExponent64 (p b m z : Nat) (hb : 1≤b) (hz0 : 1≤z)
    (hz : z ≡ 1 [MOD p^b]) : z^(p^m) ≡ 1 [MOD p^(b+m)] := by
  induction m with
  | zero => simpa using hz
  | succ m ih =>
    rw [pow_succ,pow_mul,show b+(m+1)=(b+m)+1 by omega]
    exact principalStep64 p (b+m) (z^(p^m)) (by omega) (one_le_pow₀ hz0) ih

/-- Modular inverse exponent v with uv=1+p^m*k recovers the base at
    every depth allowed by the actual equation. -/
theorem recoverRoot64 (p b m C z u v k : Nat) (hb : 1≤b) (hz0 : 1≤z)
    (hz : z ≡ 1 [MOD p^b]) (hinv : u*v=1+p^m*k)
    (h : C*z^u ≡ 1 [MOD p^(b+m)]) :
    C^v*z ≡ 1 [MOD p^(b+m)] := by
  have H := h.pow v
  have hzpow : z^(1+p^m*k)=z*(z^(p^m))^k := by rw [pow_add,pow_one,pow_mul]
  rw [mul_pow,←pow_mul,hinv,one_pow,hzpow] at H
  have hp := (principalExponent64 p b m z hb hz0 hz).pow k
  have H1 : z*(z^(p^m))^k ≡ z [MOD p^(b+m)] := by simpa using hp.mul_left z
  exact (H1.mul_left (C^v)).symm.trans H

/-- Arbitrary-depth injectivity for two principal units with u<p, from
    the classical odd-prime lifting-the-exponent theorem in Mathlib. -/
theorem injectPrincipal64 (p b n x y u : Nat) (hp : p.Prime) (hp5 : 5≤p)
    (hu : 0<u) (hup : u<p) (hb : 1≤b) (hxy : y<x)
    (hx : x ≡ 1 [MOD p^b]) (hy : y ≡ 1 [MOD p^b])
    (hm : x^u ≡ y^u [MOD p^n]) :
    x ≡ y [MOD p^n] := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpdiv : p∣p^b := dvd_pow_self p (by omega)
  have hx1 := hx.of_dvd hpdiv
  have hy1 := hy.of_dvd hpdiv
  have hdiff : p∣x-y := (Nat.modEq_iff_dvd' hxy.le).mp (hy1.trans hx1.symm)
  have hnot : ¬p∣x := by
    intro H
    exact hp.not_dvd_one ((hx1.dvd_iff (dvd_refl _)).mp H)
  have hnu : ¬p∣u := fun H => (not_le_of_gt hup) (Nat.le_of_dvd hu H)
  have hval := padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) hxy hdiff hnot hu.ne'
  rw [padicValNat.eq_zero_of_not_dvd hnu,add_zero] at hval
  have hpow : y^u<x^u := Nat.pow_lt_pow_left hxy hu.ne'
  have H : p^n∣x^u-y^u := (Nat.modEq_iff_dvd' hpow.le).mp hm.symm
  have H1 := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hpow)).mp H
  rw [hval] at H1
  exact ((Nat.modEq_iff_dvd' hxy.le).mpr
    ((padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hxy)).mpr H1)).symm

/-- Equal shifts imply that the two a-exponents differ by a period
    of 2 modulo p^(min(d1,d2)-b). -/
theorem equalShiftDeep64 (p b a1 a2 q1 q2 c1 c2 d1 d2 t u : Nat)
    (hp : p.Prime) (hp5 : 5≤p) (hb : 1≤b) (ha : a1<a2)
    (hu : 0<u) (hup : u<p) (htu : u≤t) (hbd1 : b≤d1) (hbd2 : b≤d2)
    (hx1 : 2^a1*p^b+1=3*q1) (hx2 : 2^a2*p^b+1=3*q2)
    (hy1 : 2^c1*p^d1+1=3^t*q1^u) (hy2 : 2^c2*p^d2+1=3^t*q2^u) :
    2^(a2-a1) ≡ 1 [MOD p^(min d1 d2-b)] := by
  let n := min d1 d2
  let P := p^b
  let U := 2^a1
  let R := 2^(a2-a1)
  have hn : b≤n := le_min hbd1 hbd2
  have hA : 2^a2=R*U := by unfold R U; rw [←pow_add,Nat.sub_add_cancel ha.le]
  have H1 := shifted63 p q1 a1 b c1 d1 t u htu hx1 hy1
  have H2 := shifted63 p q2 a2 b c2 d2 t u htu hx2 hy2
  rw [hA] at H2
  change 3^(t-u)*(1+P*U)^u=1+2^c1*p^d1 at H1
  change 3^(t-u)*(1+P*(R*U))^u=1+2^c2*p^d2 at H2
  have hl1 : 3^(t-u)*(1+P*U)^u ≡ 1 [MOD p^n] := by
    rw [H1]
    have hdiv : p^n∣2^c1*p^d1 := dvd_mul_of_dvd_right (pow_dvd_pow p (min_le_left _ _)) _
    exact (Nat.ModEq.refl 1).add hdiv.modEq_zero_nat
  have hl2 : 3^(t-u)*(1+P*(R*U))^u ≡ 1 [MOD p^n] := by
    rw [H2]
    have hdiv : p^n∣2^c2*p^d2 := dvd_mul_of_dvd_right (pow_dvd_pow p (min_le_right _ _)) _
    exact (Nat.ModEq.refl 1).add hdiv.modEq_zero_nat
  have hp3 : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr (fun H => by have := Nat.le_of_dvd (by decide : 0<3) H; omega)
  have H := (hl2.trans hl1.symm).cancel_left_of_coprime (hp3.pow n (t-u))
  have hr : 1<R := Nat.one_lt_pow (by omega : a2-a1≠0) (by decide)
  have hU : 0<U := by unfold U; positivity
  have hP : 0<P := by unfold P; positivity
  have hlt : 1+P*U<1+P*(R*U) := by
    have hh := Nat.mul_lt_mul_of_pos_right hr hU
    have HH := Nat.mul_lt_mul_of_pos_left hh hP
    simpa using Nat.add_lt_add_left HH 1
  have hm1 : 1+P*(R*U) ≡ 1 [MOD p^b] := by
    change 1+P*(R*U) ≡ 1 [MOD P]
    exact (Nat.ModEq.refl 1).add ((dvd_mul_right _ _).modEq_zero_nat)
  have hm2 : 1+P*U ≡ 1 [MOD p^b] := by
    change 1+P*U ≡ 1 [MOD P]
    exact (Nat.ModEq.refl 1).add ((dvd_mul_right _ _).modEq_zero_nat)
  have H' := injectPrincipal64 p b n (1+P*(R*U)) (1+P*U) u hp hp5 hu hup hb hlt hm1 hm2 H
  have H0 := Nat.ModEq.add_left_cancel' 1 H'
  have he : p^n=P*p^(n-b) := by unfold P; rw [←pow_add,Nat.add_sub_of_le hn]
  rw [he] at H0
  have H1' := Nat.ModEq.mul_left_cancel' hP.ne' H0
  have H2' : R*U ≡ 1*U [MOD p^(n-b)] := by simpa using H1'
  exact H2'.cancel_right_of_coprime ((Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega))).pow _ _)

/-- The modular inverse root determines U itself modulo p^m, not only
    the original unit 1+p^b U. This is the exact elimination of a
    when the height bound ensures 2^a<p^m. -/
theorem recoverCoefficient64 (p b m C U W u v k : Nat) (hp : 0<p) (hb : 1≤b)
    (hinv : u*v=1+p^m*k)
    (h : C*(1+p^b*U)^u ≡ 1 [MOD p^(b+m)])
    (hW : C^v*(1+p^b*W) ≡ 1 [MOD p^(b+m)]) :
    U ≡ W [MOD p^m] := by
  have hz : 1+p^b*U ≡ 1 [MOD p^b] :=
    (Nat.ModEq.refl 1).add ((dvd_mul_right _ _).modEq_zero_nat)
  have hz0 : 1≤1+p^b*U := by omega
  have H := recoverRoot64 p b m C (1+p^b*U) u v k hb hz0 hz hinv h
  have hcop := (Nat.coprime_of_mul_modEq_one _ hW).symm
  have H1 := (H.trans hW.symm).cancel_left_of_coprime hcop
  have H2 := Nat.ModEq.add_left_cancel' 1 H1
  rw [pow_add] at H2
  exact Nat.ModEq.mul_left_cancel' (pow_pos hp _).ne' H2

theorem actualRecover64 (p q a b c d t u m v k W : Nat) (hp : 0<p) (hb : 1≤b)
    (htu : u≤t) (hd : b+m≤d)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hinv : u*v=1+p^m*k)
    (hW : (3^(t-u))^v*(1+p^b*W) ≡ 1 [MOD p^(b+m)]) :
    2^a ≡ W [MOD p^m] := by
  have h : 3^(t-u)*(1+p^b*2^a)^u ≡ 1 [MOD p^(b+m)] := by
    rw [shifted63 p q a b c d t u htu hx hy]
    exact (Nat.ModEq.refl 1).add ((dvd_mul_of_dvd_right (pow_dvd_pow p hd) _).modEq_zero_nat)
  exact recoverCoefficient64 p b m (3^(t-u)) (2^a) W u v k hp hb hinv h hW

theorem exactCoefficient64 (p m U W : Nat) (hu : U<p^m) (hw : W<p^m)
    (h : U ≡ W [MOD p^m]) : U=W := by
  unfold Nat.ModEq at h
  simpa [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hw] using h

#print axioms Stage64.principalExponent64
#print axioms Stage64.recoverRoot64
#print axioms Stage64.injectPrincipal64
#print axioms Stage64.equalShiftDeep64
#print axioms Stage64.actualRecover64
#print axioms Stage64.exactCoefficient64
end Stage64
