import Spacing63

namespace Stage79
open Stage63
set_option maxHeartbeats 1500000

/-- Keeping the two cross products in the first-digit comparison improves
    the gap between distinct exponents a with the same p and b. -/
theorem inverseSpacing79 (p b a1 a2 q1 q2 c1 c2 d1 d2 t1 t2 u1 u2 C : Nat)
    (hp : p.Prime) (hp5 : 5≤p) (hb : 6≤b) (ha : a1<a2)
    (hbd1 : 3*b≤d1) (hbd2 : 3*b≤d2)
    (hu1 : 0<u1) (hu2 : 0<u2) (hodd1 : Odd u1)
    (htu1 : 2*u1<t1) (htu2 : 2*u2<t2) (ht1 : t1<p) (ht2 : t2<p)
    (hcop1 : (t1-u1).Coprime u1) (hcop2 : (t2-u2).Coprime u2)
    (hx1 : 2^a1*p^b+1=3*q1) (hx2 : 2^a2*p^b+1=3*q2)
    (hy1 : 2^c1*p^d1+1=3^t1*q1^u1)
    (hy2 : 2^c2*p^d2+1=3^t2*q2^u2)
    (hpmin : 970000000000000<p)
    (hs1 : C*(t1-u1)*u2<180*p) (hs2 : C*(t2-u2)*u1<180*p) :
    C*p^b < p*2^(a2-a1) := by
  by_contra! hsmall
  let P := p^b
  let R := 2^(a2-a1)
  let U := 2^a1
  have hpow : 2^a2=R*U := by
    unfold R U
    rw [←pow_add,Nat.sub_add_cancel ha.le]
  have hR : 1<R := Nat.one_lt_pow (by omega : a2-a1≠0) (by decide)
  change p*R ≤ C*P at hsmall
  have hmod1 := shiftMod63 p q1 a1 b c1 d1 t1 u1 (by omega) (by omega) hx1 hy1
  have hmod2 := shiftMod63 p q2 a2 b c2 d2 t2 u2 (by omega) (by omega) hx2 hy2
  obtain ⟨h,hh,hm,hall⟩ := order63 P (t1-u1) (by omega) hmod1
  obtain ⟨k1,hk1⟩ := hall (t1-u1) hmod1
  obtain ⟨k2,hk2⟩ := hall (t2-u2) hmod2
  have h3 : 1≤(3:Nat)^h := Nat.succ_le_iff.mpr (by positivity)
  obtain ⟨A,hA⟩ := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heA : 3^h=1+P*A := by omega
  have hh180 : 180 ≤ h := by
    have hg : 1 < 3^h := Nat.one_lt_pow hh.ne' (by decide)
    have hP3 : P ≤ 3^h-1 := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h3).mp hm.symm)
    have hlow : 3^180 ≤ P := by
      have hp30 : 3^30 ≤ p := (by decide : (3:Nat)^30≤970000000000000).trans hpmin.le
      rw [show 180=30*6 by decide, pow_mul]
      exact (Nat.pow_le_pow_left hp30 6).trans (Nat.pow_le_pow_right hp.pos hb)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (by omega)
  have ht2h : h ≤ t2-u2 := Nat.le_of_dvd (by omega) ⟨k2,hk2⟩
  have hCp : C < p := by
    have H := Nat.mul_le_mul_left C (hh180.trans ht2h)
    have H' := (H.trans (Nat.le_mul_of_pos_right _ hu1)).trans_lt hs2
    rw [mul_comm C 180] at H'
    omega
  have hRP : R<P := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le C)
    exact (Nat.mul_lt_mul_of_pos_right hCp (by omega : 0<R)).trans_le hsmall
  have hP : 1<P := hR.trans hRP
  have hm1 := lattice63 p q1 a1 b c1 d1 t1 u1 h k1 A hp.pos (by omega) (by omega) hx1 hy1 hk1 heA
  have hm2 := lattice63 p q2 a2 b c2 d2 t2 u2 h k2 A hp.pos (by omega) (by omega) hx2 hy2 hk2 heA
  rw [hpow] at hm2
  have hu1p : u1<p := by omega
  have hbound1 : k2*u1<P := by
    have hk : k2 < p := by
      have := Nat.le_mul_of_pos_left k2 hh
      omega
    calc
      _ < p*p := Nat.mul_lt_mul_of_lt_of_le hk hu1p.le hp.pos
      _ = p^2 := (pow_two _).symm
      _ ≤ P := Nat.pow_le_pow_right hp.pos (by omega)
  have hbound2 : k1*u2*R<P := by
    have H : C*(k1*u2)<p := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le 180)
      calc
        180*(C*(k1*u2)) = C*(180*k1)*u2 := by ac_rfl
        _ ≤ C*(h*k1)*u2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh180))
        _ < 180*p := by rwa [←hk1]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le C)
    rw [← mul_assoc C]
    exact (Nat.mul_lt_mul_of_pos_right H (by omega : 0<R)).trans_le hsmall
  have hc1 : k1.Coprime u1 := hcop1.coprime_dvd_left ⟨h,by rw [hk1,mul_comm]⟩
  have hc2 : k2.Coprime u2 := hcop2.coprime_dvd_left ⟨h,by rw [hk2,mul_comm]⟩
  have hp2 := Nat.coprime_two_right.mpr (hp.odd_of_ne_two ((show 2<5 by decide).trans_le hp5).ne')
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

end Stage79

#print axioms Stage79.inverseSpacing79
