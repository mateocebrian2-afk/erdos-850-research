import RecoverShift63
namespace Stage64
open Stage63
set_option maxHeartbeats 0

/-- Order of 2 in an arbitrary modulus, using a witnessed positive period. -/
theorem orderTwo64 (q T : Nat) (hT : 0<T) (hm : 2^T ≡ 1 [MOD q]) :
    ∃ h : Nat, 0<h ∧ (2^h ≡ 1 [MOD q]) ∧
      ∀ n : Nat, (2^n ≡ 1 [MOD q]) → h∣n := by
  classical
  have H : ∃ n : Nat, 0<n ∧ (2^n ≡ 1 [MOD q]) := ⟨T,hT,hm⟩
  let h := Nat.find H
  obtain ⟨hp,hh⟩ := Nat.find_spec H
  change 0<h at hp
  change 2^h ≡ 1 [MOD q] at hh
  refine ⟨h,hp,hh,?_⟩
  intro n hn
  have hpow : 2^(h*(n/h)) ≡ 1 [MOD q] := by
    rw [pow_mul]
    simpa using hh.pow (n/h)
  have hrem : 2^n ≡ 2^(n%h) [MOD q] := by
    have heq : 2^n=2^(n%h)*2^(h*(n/h)) := by rw [←pow_add,Nat.mod_add_div]
    rw [heq]
    simpa using hpow.mul_left (2^(n%h))
  have hr := hrem.symm.trans hn
  have hrlt := Nat.mod_lt n hp
  have hr0 : n%h=0 := by
    by_contra! hne
    exact Nat.find_min H hrlt ⟨Nat.pos_of_ne_zero hne,hr⟩
  exact Nat.dvd_of_mod_eq_zero hr0

theorem qSquareBase64 (q : Nat) (hq : 1≤q) :
    (3*q-1)^2=1+q*(9*q-6) := by
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub (by omega : 1≤3*q),Nat.cast_sub (by omega : 6≤9*q)]
  ring

theorem qPeriod64 (q J D : Nat) (hq : 1≤q)
    (hm : 2^J ≡ (3*q-1)^D [MOD q^2]) :
    2^(2*J) ≡ 1 [MOD q] := by
  have H := hm.pow 2
  rw [←pow_mul,←pow_mul,Nat.mul_comm J 2,Nat.mul_comm D 2,pow_mul (3*q-1) 2 D,qSquareBase64 q hq] at H
  have H1 := H.of_dvd (dvd_pow_self q (by decide : 2≠0))
  have hbase : 1+q*(9*q-6) ≡ 1 [MOD q] :=
    (Nat.ModEq.refl 1).add ((dvd_mul_right _ _).modEq_zero_nat)
  exact H1.trans (by simpa using hbase.pow D)

/-- Squaring changes the q-side sign to principal units. The first
    q-adic digit gives a linear relation for ell=2J/h and D. -/
theorem qLattice64 (q J D h ell A : Nat) (hq : 1≤q)
    (hm : 2^J ≡ (3*q-1)^D [MOD q^2])
    (hh : 2*J=h*ell) (hA : 2^h=1+q*A) :
    ell*A+D*6 ≡ 0 [MOD q] := by
  have H := hm.pow 2
  rw [←pow_mul,←pow_mul,Nat.mul_comm J 2,Nat.mul_comm D 2,hh,pow_mul 2 h ell,hA,
    pow_mul (3*q-1) 2 D,qSquareBase64 q hq] at H
  have H1 := (firstDigit63 q A ell).symm.trans (H.trans (firstDigit63 q (9*q-6) D))
  have H2 := Nat.ModEq.add_left_cancel' 1 H1
  rw [pow_two] at H2
  have H3 := Nat.ModEq.mul_left_cancel' (by omega : q≠0) H2
  have H4 := H3.add_right (D*6)
  have he : D*(9*q-6)+D*6=q*(D*9) := by
    have h : 9*q-6+6=9*q := by omega
    rw [←mul_add,h]; ring
  rw [he] at H4
  exact H4.trans ((dvd_mul_right _ _).modEq_zero_nat)

/-- Coprimality of the normalized determinant J and odd D follows
    from D coprime to B and c, and J+cB=aD. -/
theorem qPrimitive64 (J D B c a : Nat) (hDB : D.Coprime B) (hDc : D.Coprime c)
    (hDodd : Odd D) (h : J+c*B=a*D) :
    D.Coprime (2*J) := by
  have hDcB := hDc.mul_right hDB
  have hc : D.Coprime J := by
    by_contra! hn
    obtain ⟨l,hlp,hlD,hlJ⟩ := (Nat.Prime.not_coprime_iff_dvd.mp hn)
    have H : l∣J+c*B := by rw [h]; exact dvd_mul_of_dvd_right hlD _
    have hlcB := (Nat.dvd_add_iff_right hlJ).mpr H
    exact hlp.not_dvd_one ((Nat.dvd_gcd hlD hlcB).trans (by rw [hDcB]))
  exact (Nat.coprime_two_right.mpr hDodd).mul_right hc

theorem cubeCross64 (q J D : Nat) (hq : 8<q)
    (hJ : J^3<q) (hD : D^3<q) :
    2*J*D<q := by
  have hq0 : 0<q := by omega
  have H1 : J^3*D^3<q*q := by
    exact Nat.mul_lt_mul_of_lt_of_le hJ hD.le hq0
  have H2 : (2*J*D)^3<q^3 := by
    calc
      _ = 8*(J^3*D^3) := by ring
      _ < 8*(q*q) := Nat.mul_lt_mul_of_pos_left H1 (by decide)
      _ < q*(q*q) := Nat.mul_lt_mul_of_pos_right hq (by positivity)
      _ = _ := by ring
  by_contra! h
  exact (not_lt_of_ge (Nat.pow_le_pow_left h _)) H2

/-- The q-side determinant pair (J,D) is itself uniquely recoverable
    from q, provided the inherited cubic strip and primitive conditions
    hold. This is a separate consistency projector, not a second proof
    of original existence or a global q bound. -/
theorem dualUnique64 (q J1 J2 D1 D2 : Nat) (hq : q.Prime) (hq11 : 11≤q)
    (hJ1 : 0<J1) (hJ2 : 0<J2)
    (hJ1small : J1^3<q) (hJ2small : J2^3<q)
    (hD1small : D1^3<q) (hD2small : D2^3<q)
    (hcop1 : D1.Coprime (2*J1)) (hcop2 : D2.Coprime (2*J2))
    (hm1 : 2^J1 ≡ (3*q-1)^D1 [MOD q^2])
    (hm2 : 2^J2 ≡ (3*q-1)^D2 [MOD q^2]) :
    J1=J2 ∧ D1=D2 := by
  have hP1 := qPeriod64 q J1 D1 (by omega) hm1
  have hP2 := qPeriod64 q J2 D2 (by omega) hm2
  obtain ⟨h,hh,hm,hall⟩ := orderTwo64 q (2*J1) (by omega) hP1
  obtain ⟨l1,hl1⟩ := hall (2*J1) hP1
  obtain ⟨l2,hl2⟩ := hall (2*J2) hP2
  have hl1p : 0<l1 := by by_contra! h; simp [show l1=0 by omega] at hl1;omega
  have hl2p : 0<l2 := by by_contra! h; simp [show l2=0 by omega] at hl2;omega
  have h3 : 1≤(2:Nat)^h := Nat.succ_le_iff.mpr (by positivity)
  obtain ⟨A,hA⟩ := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heA : 2^h=1+q*A := by omega
  have hL1 := qLattice64 q J1 D1 h l1 A (by omega) hm1 hl1 heA
  have hL2 := qLattice64 q J2 D2 h l2 A (by omega) hm2 hl2 heA
  have hle1 : l1≤2*J1 := hl1 ▸ Nat.le_mul_of_pos_left _ hh
  have hle2 : l2≤2*J2 := hl2 ▸ Nat.le_mul_of_pos_left _ hh
  have hc1 : l1.Coprime D1 := hcop1.symm.coprime_dvd_left ⟨h,by rw [hl1,mul_comm]⟩
  have hc2 : l2.Coprime D2 := hcop2.symm.coprime_dvd_left ⟨h,by rw [hl2,mul_comm]⟩
  have hbound1 : l2*D1<q := (Nat.mul_le_mul_right _ hle2).trans_lt (cubeCross64 q J2 D1 (by omega) hJ2small hD1small)
  have hbound2 : l1*D2<q := (Nat.mul_le_mul_right _ hle1).trans_lt (cubeCross64 q J1 D2 (by omega) hJ1small hD2small)
  have hqc : q.Coprime 6 := hq.coprime_iff_not_dvd.mpr (fun H => by have := Nat.le_of_dvd (by decide : 0<6) H; omega)
  obtain ⟨hl,hd⟩ := uniqueSmallFraction63 q 6 A l1 l2 D1 D2 hqc hl1p hl2p hc1 hc2 hbound1 hbound2 hL1 hL2
  rw [hl] at hl1
  omega

/-- Derive the q^2 congruence from the original equations and the
    normalized determinant identity, without assuming that congruence. -/
theorem qOriginal64 (p q a b c d t u B D J : Nat)
    (hp : 0<p) (hq : 0<q) (hu : 2≤u) (hB : 2∣B)
    (hJ : J+c*B=a*D) (hrel : d*B=b*D)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    2^J ≡ (3*q-1)^D [MOD q^2] := by
  let X := 2^a*p^b
  let Y := 2^c*p^d
  have hY : 0<Y := by unfold Y; positivity
  have hX : X=3*q-1 := by unfold X;omega
  have hh : 2^J*Y^B=X^D := by
    unfold X Y
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←mul_assoc,←pow_add,hJ,hrel]
  have hdiv : q^2∣Y+1 := by
    change 2^c*p^d+1=3^t*q^u at hy
    change q^2∣2^c*p^d+1
    rw [hy]
    exact dvd_mul_of_dvd_right (pow_dvd_pow q hu) _
  have hY2 : Y^2 ≡ 1 [MOD q^2] := by
    have H : Y^2-1=(Y+1)*(Y-1) := by
      apply Int.ofNat_inj.mp
      push_cast [Nat.cast_sub (show 1≤Y^2 by exact Nat.succ_le_iff.mpr (by positivity)),
        Nat.cast_sub (by omega : 1≤Y)]
      ring
    exact ((Nat.modEq_iff_dvd' (show 1≤Y^2 by exact Nat.succ_le_iff.mpr (by positivity))).mpr
      (H ▸ dvd_mul_of_dvd_left hdiv (Y-1))).symm
  obtain ⟨k,hk⟩ := hB
  have hYB : Y^B ≡ 1 [MOD q^2] := by
    rw [hk,pow_mul]
    simpa using hY2.pow k
  have H := hYB.mul_left (2^J)
  rw [hh,hX,mul_one] at H
  exact H.symm

#print axioms Stage64.qLattice64
#print axioms Stage64.qPrimitive64
#print axioms Stage64.dualUnique64
#print axioms Stage64.qOriginal64
end Stage64
