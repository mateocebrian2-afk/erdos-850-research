import HigherSpacing64
import RootRecovery64
namespace Stage64
open Stage63
set_option maxHeartbeats 0

/-- Two distinct dyadic exponents in the inverse strip obey a low/high
    dichotomy. The low branch can use one or two further p-adic digits;
    in the high branch the actual shifts coincide and the full depth
    of the shared equation forces a much larger period. -/
theorem inversePair64 (p b a1 a2 q1 q2 c1 c2 d1 d2 t1 t2 u1 u2 : Nat)
    (hp : p.Prime) (hp5 : 5≤p) (hb : 6≤b) (ha : a1<a2)
    (hbd1 : 3*b≤d1) (hbd2 : 3*b≤d2)
    (hu1 : 0<u1) (hu2 : 0<u2)
    (htu1 : 2*u1<t1) (htu2 : 2*u2<t2) (ht1 : t1<2*p) (ht2 : t2<2*p)
    (hcop1 : (t1-u1).Coprime u1) (hcop2 : (t2-u2).Coprime u2)
    (hnd1 : ¬p∣t1-u1) (hnd2 : ¬p∣t2-u2)
    (hx1 : 2^a1*p^b+1=3*q1) (hx2 : 2^a2*p^b+1=3*q2)
    (hy1 : 2^c1*p^d1+1=3^t1*q1^u1)
    (hy2 : 2^c2*p^d2+1=3^t2*q2^u2) :
    let R := 2^(a2-a1)
    (¬ R ≡ 1 [MOD p^3]) ∧
      (∀ m : Nat, m≤2 → (R ≡ 1 [MOD p^m]) → p^(b+m)<2*p*p*R)
    ∨ (t1=t2 ∧ u1=u2 ∧ (R ≡ 1 [MOD p^(min d1 d2-b)])) := by
  dsimp only
  let P := p^b
  let R := 2^(a2-a1)
  let U := 2^a1
  change ((¬ R ≡ 1 [MOD p^3]) ∧ (∀ m : Nat, m≤2 → (R ≡ 1 [MOD p^m]) → p^(b+m)<2*p*p*R)) ∨ _
  have hP : 0<P := by unfold P; positivity
  have hR : 0<R := by unfold R; positivity
  have hpow : 2^a2=R*U := by unfold R U; rw [←pow_add,Nat.sub_add_cancel ha.le]
  have hmod1 := shiftMod63 p q1 a1 b c1 d1 t1 u1 (by omega) (by omega) hx1 hy1
  have hmod2 := shiftMod63 p q2 a2 b c2 d2 t2 u2 (by omega) (by omega) hx2 hy2
  obtain ⟨h,hh,hm,hall⟩ := order63 P (t1-u1) (by omega) hmod1
  obtain ⟨k1,hk1⟩ := hall (t1-u1) hmod1
  obtain ⟨k2,hk2⟩ := hall (t2-u2) hmod2
  have hk1p : 0<k1 := by by_contra! h; simp [show k1=0 by omega] at hk1;omega
  have hk2p : 0<k2 := by by_contra! h; simp [show k2=0 by omega] at hk2;omega
  have hle1 : k1≤h*k1 := Nat.le_mul_of_pos_left _ hh
  have hle2 : k2≤h*k2 := Nat.le_mul_of_pos_left _ hh
  have hkb1 : k1<2*p := by omega
  have hkb2 : k2<2*p := by omega
  have hu1p : u1<p := by omega
  have hu2p : u2<p := by omega
  have hc1 : k1.Coprime u1 := hcop1.coprime_dvd_left ⟨h,by rw [hk1,mul_comm]⟩
  have hc2 : k2.Coprime u2 := hcop2.coprime_dvd_left ⟨h,by rw [hk2,mul_comm]⟩
  have hp2 := Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega))
  have hp3 : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr (fun H => by have := Nat.le_of_dvd (by decide : 0<3) H; omega)
  have hPU : P.Coprime U := hp2.pow _ _
  have hPR : P.Coprime R := hp2.pow _ _
  have H1 := shiftedCube63 p q1 a1 b c1 d1 t1 u1 (by omega) hbd1 hx1 hy1
  have H2 := shiftedCube63 p q2 a2 b c2 d2 t2 u2 (by omega) hbd2 hx2 hy2
  rw [hk1,pow_mul] at H1
  rw [hk2,pow_mul,hpow] at H2
  have hC : (P^3).Coprime (3^h) := ((hp3.pow_left b).pow_left 3).pow_right h
  have H := cross64 (P^3) (3^h) (1+P*U) (1+P*(R*U)) k1 k2 u1 u2 hC H1 H2
  have hAl : u1*k2<2*p*p := by
    rw [mul_comm u1 k2]
    exact Nat.mul_lt_mul_of_lt_of_le hkb2 hu1p.le hp.pos
  have hBl : u2*k1<2*p*p := by
    rw [mul_comm u2 k1]
    exact Nat.mul_lt_mul_of_lt_of_le hkb1 hu2p.le hp.pos
  have hPu2 : P.Coprime u2 := (hp.coprime_iff_not_dvd.mpr (fun H => (not_le_of_gt hu2p) (Nat.le_of_dvd hu2 H))).pow_left _
  have hk1nd : ¬p∣k1 := fun H => hnd1 (by rw [hk1]; exact dvd_mul_of_dvd_right H _)
  have hPk1 : P.Coprime k1 := (hp.coprime_iff_not_dvd.mpr hk1nd).pow_left _
  have hBRU : P.Coprime (u2*k1*R*U^2) := ((hPu2.mul_right hPk1).mul_right hPR).mul_right (hPU.pow_right 2)
  by_cases hhigh : R ≡ 1 [MOD p^3]
  · right
    have Hlt : 2*p*p<p^3 := by
      have hh := Nat.mul_lt_mul_of_pos_right (show 2<p by omega) hp.pos
      simpa [pow_succ,pow_two] using Nat.mul_lt_mul_of_pos_right hh hp.pos
    have he := highEqual64 P (p^3) U R (u1*k2) (u2*k1) hP hPU
      (pow_dvd_pow p (by omega)) hhigh (hAl.trans Hlt) (hBl.trans Hlt) H
    have heq : k2*u1=k1*u2 := by simpa [mul_comm] using he
    have hk12 : k1∣k2 := hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right k1 u2)
    have hk21 : k2∣k1 := hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right k2 u1)
    have hk := Nat.dvd_antisymm hk12 hk21
    have hu : u1=u2 := by rw [←hk] at heq; exact Nat.eq_of_mul_eq_mul_left hk1p heq
    have ht : t1=t2 := by rw [hk] at hk1; omega
    subst t2
    subst u2
    exact ⟨rfl,rfl,equalShiftDeep64 p b a1 a2 q1 q2 c1 c2 d1 d2 t1 u1
      hp hp5 (by omega) ha hu1 hu1p (by omega) (by omega) (by omega) hx1 hx2 hy1 hy2⟩
  · left
    refine ⟨hhigh,?_⟩
    intro m hm hRm
    have hdvd : p^m∣P := pow_dvd_pow p (by omega)
    have hnR : ¬R ≡ 1 [MOD P] := fun H => hhigh (H.of_dvd (pow_dvd_pow p (by omega)))
    have h2U : (P*p^m).Coprime (2*U) := by
      unfold P U
      rw [←pow_add]
      exact (hp2.pow_left (b+m)).mul_right (hp2.pow (b+m) a1)
    have answer := lowGap64 P (p^m) U R (u1*k2) (u2*k1) (2*p*p) hP
      (by positivity) (by positivity) hR hdvd hRm hnR hPU h2U hBRU hAl hBl H
    unfold P at answer
    rwa [←pow_add] at answer

/-- The high case becomes a separation linear in u, rather than a
    constant number of p-adic digits. -/
theorem highNumericalGap64 (p a1 a2 b d1 d2 u : Nat) (hp : 1<p) (ha : a1<a2)
    (hbd1 : (u+2)*b<d1) (hbd2 : (u+2)*b<d2)
    (h : 2^(a2-a1) ≡ 1 [MOD p^(min d1 d2-b)]) :
    p^((u+1)*b)<2^(a2-a1) := by
  have hR : 1<2^(a2-a1) := Nat.one_lt_pow (by omega : a2-a1≠0) (by decide)
  have hdiv : p^(min d1 d2-b)∣2^(a2-a1)-1 :=
    (Nat.modEq_iff_dvd' hR.le).mp h.symm
  have H := Nat.le_of_dvd (Nat.sub_pos_of_lt hR) hdiv
  have hb : (u+1)*b≤min d1 d2-b := by
    have h := lt_min hbd1 hbd2
    rw [Nat.add_mul] at h ⊢
    omega
  exact ((Nat.pow_le_pow_right (by omega : 0<p) hb).trans H).trans_lt (by omega)

#print axioms Stage64.inversePair64
#print axioms Stage64.highNumericalGap64
end Stage64
