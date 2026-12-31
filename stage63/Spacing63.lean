import RecoverShift63
namespace Stage63
set_option maxHeartbeats 0

/-- Two first-digit solutions with U2=R*U1 must be related by scaling
    when both cross products are smaller than the modulus. -/
theorem nearbyFractions63 (P U A R k1 k2 u1 u2 : Nat)
    (hcop : P.Coprime U) (huR : u1.Coprime R)
    (hu1 : 0<u1) (h1 : k1.Coprime u1) (h2 : k2.Coprime u2)
    (hbound1 : k2*u1<P) (hbound2 : k1*u2*R<P)
    (hm1 : k1*A+u1*U ≡ 0 [MOD P])
    (hm2 : k2*A+u2*(R*U) ≡ 0 [MOD P]) :
    u1=u2 ∧ k2=k1*R := by
  have H := (hm1.mul_left k2).trans (hm2.mul_left k1).symm
  have hleft : k2*(k1*A+u1*U)=k1*k2*A+(k2*u1)*U := by ring
  have hright : k1*(k2*A+u2*(R*U))=k1*k2*A+(k1*u2*R)*U := by ring
  rw [hleft,hright] at H
  have H' := (Nat.ModEq.add_left_cancel' (k1*k2*A) H).cancel_right_of_coprime hcop
  have heq : k2*u1=k1*u2*R := by
    unfold Nat.ModEq at H'
    simpa [Nat.mod_eq_of_lt hbound1,Nat.mod_eq_of_lt hbound2] using H'
  have hu12 : u1∣u2 := by
    have H : u1∣k1*(u2*R) := by
      rw [←mul_assoc,←heq]; exact dvd_mul_left _ _
    exact huR.dvd_of_dvd_mul_right (h1.symm.dvd_of_dvd_mul_left H)
  have hu21 : u2∣u1 := by
    have H : u2∣k2*u1 := by rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact h2.symm.dvd_of_dvd_mul_left H
  have hu := Nat.dvd_antisymm hu12 hu21
  subst u2
  have hh : k2*u1=(k1*R)*u1 := by rw [heq]; ring
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right hu1 hh⟩

/-- Doubled quadratic expansion: avoids division by 2. -/
theorem secondDigit63 (P U n : Nat) :
    2*(1+P*U)^n ≡ 2+2*n*P*U+n*(n-1)*P^2*U^2 [MOD P^3] := by
  induction n with
  | zero => simp only [pow_zero,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.mul_one]; exact Nat.ModEq.refl _
  | succ n ih =>
    have H := ih.mul_right (1+P*U)
    have hcoef : n*(n-1)+2*n=(n+1)*n := by
      cases n with
      | zero => decide
      | succ k => simp only [Nat.succ_sub_one]; ring
    have heq : (2+2*n*P*U+n*(n-1)*P^2*U^2)*(1+P*U) =
        2+2*(n+1)*P*U+(n+1)*n*P^2*U^2+P^3*(n*(n-1)*U^3) := by
      calc
        _ = 2+2*(n+1)*P*U+(n*(n-1)+2*n)*P^2*U^2+P^3*(n*(n-1)*U^3) := by ring
        _ = _ := by rw [hcoef]
    rw [heq, mul_assoc,←pow_succ] at H
    exact H.trans ((Nat.ModEq.refl _).add ((dvd_mul_right _ _).modEq_zero_nat))

/-- If two powers of the same powered principal unit agree one more
    digit after scaling, the scaling factor itself is 1 mod P. -/
theorem scaleObstruction63 (P U R u : Nat) (hP : 0<P) (hR : 0<R) (hu : 0<u)
    (hcop : P.Coprime (u*R*U^2))
    (hm : (1+P*U)^(R*u) ≡ (1+P*(R*U))^u [MOD P^3]) :
    R ≡ 1 [MOD P] := by
  have H := (secondDigit63 P U (R*u)).symm.trans ((hm.mul_left 2).trans (secondDigit63 P (R*U) u))
  have hs : 2+2*(R*u)*P*U=2+2*u*P*(R*U) := by ring
  rw [←hs] at H
  have H' := Nat.ModEq.add_left_cancel' (2+2*(R*u)*P*U) H
  have hlin : (R*u)*(R*u-1)*P^2*U^2=P^2*((R*u)*(R*u-1)*U^2) := by ring
  have hlin' : u*(u-1)*P^2*(R*U)^2=P^2*(u*(u-1)*R^2*U^2) := by ring
  rw [hlin,hlin',show P^3=P^2*P by ring] at H'
  have H'' := Nat.ModEq.mul_left_cancel' (show P^2≠0 by positivity) H'
  have hid : (R*u)*(R*u-1)*U^2=u*(u-1)*R^2*U^2+(u*R*U^2)*(R-1) := by
    have HR : (1:Nat)≤R := by omega
    have HU : (1:Nat)≤u := by omega
    have HRU : 1≤R*u := Nat.succ_le_iff.mpr (by positivity)
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub HR,Nat.cast_sub HU,Nat.cast_sub HRU]
    ring
  rw [hid] at H''
  have H0 : u*(u-1)*R^2*U^2+(u*R*U^2)*(R-1) ≡ u*(u-1)*R^2*U^2+0 [MOD P] := by simpa using H''
  have H1 := Nat.ModEq.add_left_cancel' (u*(u-1)*R^2*U^2) H0
  have H2 : (u*R*U^2)*(R-1) ≡ (u*R*U^2)*0 [MOD P] := by simpa using H1
  have H3 := H2.cancel_left_of_coprime hcop
  have H4 := H3.add_right 1
  simpa [Nat.sub_add_cancel (by omega : 1≤R)] using H4

/-- Direct obstruction phrased at the two original shifted congruences. -/
theorem scaledShiftImpossible63 (P U R u C : Nat) (hP : 1<P)
    (hR : 1<R) (hRP : R<P) (hu : 0<u)
    (hcop : P.Coprime (u*R*U^2)) (hC : (P^3).Coprime (C^R))
    (h1 : C*(1+P*U)^u ≡ 1 [MOD P^3])
    (h2 : C^R*(1+P*(R*U))^u ≡ 1 [MOD P^3]) : False := by
  have H := h1.pow R
  rw [mul_pow,←pow_mul,Nat.mul_comm u R,one_pow] at H
  have H' := (H.trans h2.symm).cancel_left_of_coprime hC
  have H'' := scaleObstruction63 P U R u (by omega) (by omega) hu hcop H'
  unfold Nat.ModEq at H''
  rw [Nat.mod_eq_of_lt hRP,Nat.mod_eq_of_lt hP] at H''
  omega

theorem shiftedCube63 (p q a b c d t u : Nat) (hu : u≤t) (hbd : 3*b≤d)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    3^(t-u)*(1+p^b*2^a)^u ≡ 1 [MOD (p^b)^3] := by
  rw [shifted63 p q a b c d t u hu hx hy]
  have hdiv : (p^b)^3∣2^c*p^d := by
    rw [←pow_mul,Nat.mul_comm b 3]
    exact dvd_mul_of_dvd_right (pow_dvd_pow p hbd) _
  exact (Nat.ModEq.refl 1).add hdiv.modEq_zero_nat

/-- Two distinct a-exponents cannot lie too close together for the same
    p,b. This uses the first and second p-adic digits together. -/
theorem inverseSpacing63 (p b a1 a2 q1 q2 c1 c2 d1 d2 t1 t2 u1 u2 : Nat)
    (hp : p.Prime) (hp5 : 5≤p) (hb : 6≤b) (ha : a1<a2)
    (hbd1 : 3*b≤d1) (hbd2 : 3*b≤d2)
    (hu1 : 0<u1) (hu2 : 0<u2) (hodd1 : Odd u1)
    (htu1 : 2*u1<t1) (htu2 : 2*u2<t2) (ht1 : t1<2*p) (ht2 : t2<2*p)
    (hcop1 : (t1-u1).Coprime u1) (hcop2 : (t2-u2).Coprime u2)
    (hx1 : 2^a1*p^b+1=3*q1) (hx2 : 2^a2*p^b+1=3*q2)
    (hy1 : 2^c1*p^d1+1=3^t1*q1^u1)
    (hy2 : 2^c2*p^d2+1=3^t2*q2^u2) :
    p^b<2*p*p*2^(a2-a1) := by
  by_contra! hsmall
  let P := p^b
  let R := 2^(a2-a1)
  let U := 2^a1
  have hpow : 2^a2=R*U := by
    unfold R U
    rw [←pow_add,Nat.sub_add_cancel ha.le]
  have hR : 1<R := Nat.one_lt_pow (by omega : a2-a1≠0) (by decide)
  have hRP : R<P := by
    have H : R<2*p*p*R := by
      have hh := Nat.mul_lt_mul_of_pos_right (show 1<2*p*p by nlinarith) (show 0<R by omega)
      simpa using hh
    exact H.trans_le hsmall
  have hP : 1<P := hR.trans hRP
  have hmod1 := shiftMod63 p q1 a1 b c1 d1 t1 u1 (by omega) (by omega) hx1 hy1
  have hmod2 := shiftMod63 p q2 a2 b c2 d2 t2 u2 (by omega) (by omega) hx2 hy2
  obtain ⟨h,hh,hm,hall⟩ := order63 P (t1-u1) (by omega) hmod1
  obtain ⟨k1,hk1⟩ := hall (t1-u1) hmod1
  obtain ⟨k2,hk2⟩ := hall (t2-u2) hmod2
  have h3 : 1≤(3:Nat)^h := Nat.succ_le_iff.mpr (by positivity)
  obtain ⟨A,hA⟩ := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heA : 3^h=1+P*A := by omega
  have hm1 := lattice63 p q1 a1 b c1 d1 t1 u1 h k1 A hp.pos (by omega) (by omega) hx1 hy1 hk1 heA
  have hm2 := lattice63 p q2 a2 b c2 d2 t2 u2 h k2 A hp.pos (by omega) (by omega) hx2 hy2 hk2 heA
  rw [hpow] at hm2
  have hle1 : k1≤h*k1 := Nat.le_mul_of_pos_left _ hh
  have hle2 : k2≤h*k2 := Nat.le_mul_of_pos_left _ hh
  have hkb1 : k1<2*p := by omega
  have hkb2 : k2<2*p := by omega
  have hu1p : u1<p := by omega
  have hu2p : u2<p := by omega
  have hbound1 : k2*u1<P := by
    have H := Nat.mul_lt_mul_of_lt_of_le hkb2 hu1p.le hp.pos
    have HR : 2*p*p≤2*p*p*R := Nat.le_mul_of_pos_right _ (by omega)
    exact H.trans_le (HR.trans hsmall)
  have hbound2 : k1*u2*R<P := by
    have H := Nat.mul_lt_mul_of_lt_of_le hkb1 hu2p.le hp.pos
    exact (Nat.mul_lt_mul_of_pos_right H (by omega)).trans_le hsmall
  have hc1 : k1.Coprime u1 := hcop1.coprime_dvd_left ⟨h,by rw [hk1,mul_comm]⟩
  have hc2 : k2.Coprime u2 := hcop2.coprime_dvd_left ⟨h,by rw [hk2,mul_comm]⟩
  have hp2 := Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega))
  have hPU : P.Coprime U := hp2.pow _ _
  have huR : u1.Coprime R := (Nat.coprime_two_right.mpr hodd1).pow_right _
  obtain ⟨hequ,heqk⟩ := nearbyFractions63 P U A R k1 k2 u1 u2 hPU huR hu1 hc1 hc2 hbound1 hbound2 hm1 hm2
  have hT : t2-u2=(t1-u1)*R := by rw [hk1,hk2,heqk,mul_assoc]
  have H1 := shiftedCube63 p q1 a1 b c1 d1 t1 u1 (by omega) hbd1 hx1 hy1
  have H2 := shiftedCube63 p q2 a2 b c2 d2 t2 u2 (by omega) hbd2 hx2 hy2
  rw [hT,pow_mul,hpow,←hequ] at H2
  have hPu : P.Coprime u1 := (hp.coprime_iff_not_dvd.mpr (fun H => (not_le_of_gt hu1p) (Nat.le_of_dvd hu1 H))).pow_left _
  have hPR : P.Coprime R := hp2.pow _ _
  have hcop : P.Coprime (u1*R*U^2) := (hPu.mul_right hPR).mul_right (hPU.pow_right 2)
  have hp3 : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr (fun H => by have := Nat.le_of_dvd (by decide : 0<3) H; omega)
  have hC : (P^3).Coprime ((3^(t1-u1))^R) := (((hp3.pow_left b).pow_left 3).pow_right (t1-u1)).pow_right R
  exact scaledShiftImpossible63 P U R u1 (3^(t1-u1)) hP hR hRP hu1 hcop hC H1 H2

#print axioms Stage63.nearbyFractions63
#print axioms Stage63.secondDigit63
#print axioms Stage63.scaleObstruction63
#print axioms Stage63.scaledShiftImpossible63
#print axioms Stage63.inverseSpacing63
end Stage63
