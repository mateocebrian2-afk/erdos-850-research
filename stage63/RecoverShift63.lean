import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
namespace Stage63
set_option maxHeartbeats 0

/-- First digit of a general powered principal unit. -/
theorem firstDigit63 (P U n : Nat) :
    (1+P*U)^n ≡ 1+P*(n*U) [MOD P^2] := by
  induction n with
  | zero => simp only [pow_zero,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]; exact Nat.ModEq.refl _
  | succ n ih =>
    rw [pow_succ]
    have h := ih.mul_right (1+P*U)
    have H : (1+P*(n*U))*(1+P*U) =
        1+P*((n+1)*U)+P^2*(n*U^2) := by ring
    rw [H] at h
    exact h.trans ((Nat.ModEq.refl _).add ((dvd_mul_right (P^2) (n*U^2)).modEq_zero_nat))

/-- Minimal order modulo P exists as soon as one positive shift exists,
    and divides every other such shift. No primality is needed here. -/
theorem order63 (P T : Nat) (hT : 0<T) (hm : 3^T ≡ 1 [MOD P]) :
    ∃ h : Nat, 0<h ∧ (3^h ≡ 1 [MOD P]) ∧
      ∀ n : Nat, (3^n ≡ 1 [MOD P]) → h∣n := by
  classical
  have H : ∃ n : Nat, 0<n ∧ (3^n ≡ 1 [MOD P]) := ⟨T,hT,hm⟩
  let h := Nat.find H
  obtain ⟨hp,hh⟩ := Nat.find_spec H
  change 0<h at hp
  change 3^h ≡ 1 [MOD P] at hh
  refine ⟨h,hp,hh,?_⟩
  intro n hn
  have hpow : 3^(h*(n/h)) ≡ 1 [MOD P] := by
    rw [pow_mul]
    simpa using hh.pow (n/h)
  have hrem : 3^n ≡ 3^(n%h) [MOD P] := by
    have heq : 3^n=3^(n%h)*3^(h*(n/h)) := by rw [←pow_add,Nat.mod_add_div]
    rw [heq]
    simpa using hpow.mul_left (3^(n%h))
  have hr := hrem.symm.trans hn
  have hrlt := Nat.mod_lt n hp
  have hr0 : n%h=0 := by
    by_contra! hne
    exact Nat.find_min H hrlt ⟨Nat.pos_of_ne_zero hne,hr⟩
  exact Nat.dvd_of_mod_eq_zero hr0

/-- Original equation after the common q^u factor has been substituted. -/
theorem shifted63 (p q a b c d t u : Nat) (hu : u≤t)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    3^(t-u)*(1+p^b*2^a)^u=1+2^c*p^d := by
  rw [show 1+p^b*2^a=2^a*p^b+1 by ring,hx,mul_pow,←mul_assoc,←pow_add,
    Nat.sub_add_cancel hu,←hy,add_comm]

theorem shiftMod63 (p q a b c d t u : Nat) (hu : u≤t) (hbd : b≤d)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    3^(t-u) ≡ 1 [MOD p^b] := by
  have H := shifted63 p q a b c d t u hu hx hy
  have hx1 : 1+p^b*2^a ≡ 1 [MOD p^b] := by
    simpa [add_comm] using Nat.ModEq.self_mul_add (m:=p^b) (a:=2^a) (b:=1)
  have hR : 1+2^c*p^d ≡ 1 [MOD p^b] := by
    have hdiv : p^b∣2^c*p^d :=
      dvd_mul_of_dvd_right (pow_dvd_pow p hbd) _
    exact (Nat.ModEq.refl 1).add hdiv.modEq_zero_nat
  have H1 := (hx1.pow u).mul_left (3^(t-u))
  rw [H] at H1
  simpa using H1.symm.trans hR

/-- The actual p-adic congruence, expressed using the common order h.
    A=(3^h-1)/P, T=kh, U=2^a, P=p^b. -/
theorem lattice63 (p q a b c d t u h k A : Nat) (hp : 0<p)
    (hu : u≤t) (hbd : 2*b≤d)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hT : t-u=h*k) (hA : 3^h=1+p^b*A) :
    k*A+u*2^a ≡ 0 [MOD p^b] := by
  let P := p^b
  let U := 2^a
  have hP : 0<P := by unfold P;positivity
  have H := shifted63 p q a b c d t u hu hx hy
  change 3^(t-u)*(1+P*U)^u=1+2^c*p^d at H
  have h3 : 3^(t-u) ≡ 1+P*(k*A) [MOD P^2] := by
    rw [hT,pow_mul,hA]
    exact firstDigit63 P A k
  have hprod := h3.mul (firstDigit63 P U u)
  rw [H] at hprod
  have hR : 1+2^c*p^d ≡ 1 [MOD P^2] := by
    have hdiv : P^2∣2^c*p^d := by
      unfold P
      rw [←pow_mul,Nat.mul_comm b 2]
      exact dvd_mul_of_dvd_right (pow_dvd_pow p hbd) _
    exact (Nat.ModEq.refl 1).add hdiv.modEq_zero_nat
  have heq : (1+P*(k*A))*(1+P*(u*U)) =
      1+P*(k*A+u*U)+P^2*(k*A*(u*U)) := by ring
  rw [heq] at hprod
  have hdrop : 1+P*(k*A+u*U)+P^2*(k*A*(u*U)) ≡ 1+P*(k*A+u*U) [MOD P^2] := by
    exact (Nat.ModEq.refl _).add (dvd_mul_right _ _).modEq_zero_nat
  have hsum := hdrop.symm.trans (hprod.symm.trans hR)
  have hsum' : 1+P*(k*A+u*U) ≡ 1+0 [MOD P^2] := by simpa using hsum
  have hcancel := Nat.ModEq.add_left_cancel' 1 hsum'
  rw [pow_two] at hcancel
  have hcancel' : P*(k*A+u*U) ≡ P*0 [MOD P*P] := by simpa using hcancel
  exact Nat.ModEq.mul_left_cancel' hP.ne' hcancel'

/-- Two reduced small fractions on the same modular line are identical.
    The determinant is a multiple of P but has absolute value < P. -/
theorem uniqueSmallFraction63 (P U A k1 k2 u1 u2 : Nat)
    (hcop : P.Coprime U) (hk1 : 0<k1) (hk2 : 0<k2)
    (h1 : k1.Coprime u1) (h2 : k2.Coprime u2)
    (hbound1 : k2*u1<P) (hbound2 : k1*u2<P)
    (hm1 : k1*A+u1*U ≡ 0 [MOD P]) (hm2 : k2*A+u2*U ≡ 0 [MOD P]) :
    k1=k2 ∧ u1=u2 := by
  have H := (hm1.mul_left k2).trans (hm2.mul_left k1).symm
  have hleft : k2*(k1*A+u1*U)=k1*k2*A+(k2*u1)*U := by ring
  have hright : k1*(k2*A+u2*U)=k1*k2*A+(k1*u2)*U := by ring
  rw [hleft,hright] at H
  have H' := (Nat.ModEq.add_left_cancel' (k1*k2*A) H).cancel_right_of_coprime hcop
  have heq : k2*u1=k1*u2 := by
    unfold Nat.ModEq at H'
    simpa [Nat.mod_eq_of_lt hbound1,Nat.mod_eq_of_lt hbound2] using H'
  have hk12 : k1∣k2 := h1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right k1 u2)
  have hk21 : k2∣k1 := h2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right k2 u1)
  have hk := Nat.dvd_antisymm hk12 hk21
  subst k2
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hk1 heq⟩

/-- For fixed p,a,b and the original equations, there is at most one pair
    (t,u) among the inverse candidates. The only inherited arithmetic
    hypotheses here are coprimality gcd(t,u)=1, and 2u<t<2p. -/
theorem uniqueShift63 (p q a b c1 c2 d1 d2 t1 t2 u1 u2 : Nat)
    (hp : p.Prime) (hp5 : 5≤p) (hb : 6≤b)
    (hbd1 : 2*b≤d1) (hbd2 : 2*b≤d2)
    (htu1 : 2*u1<t1) (htu2 : 2*u2<t2) (ht1 : t1<2*p) (ht2 : t2<2*p)
    (hcop1 : (t1-u1).Coprime u1) (hcop2 : (t2-u2).Coprime u2)
    (hx : 2^a*p^b+1=3*q)
    (hy1 : 2^c1*p^d1+1=3^t1*q^u1)
    (hy2 : 2^c2*p^d2+1=3^t2*q^u2) :
    t1=t2 ∧ u1=u2 := by
  let P := p^b
  have hP : 0<P := by unfold P;positivity
  have hmod1 := shiftMod63 p q a b c1 d1 t1 u1 (by omega) (by omega) hx hy1
  have hmod2 := shiftMod63 p q a b c2 d2 t2 u2 (by omega) (by omega) hx hy2
  obtain ⟨h,hh,hm,hall⟩ := order63 P (t1-u1) (by omega) hmod1
  obtain ⟨k1,hk1⟩ := hall (t1-u1) hmod1
  obtain ⟨k2,hk2⟩ := hall (t2-u2) hmod2
  have hk1p : 0<k1 := by by_contra! h; simp [show k1=0 by omega] at hk1;omega
  have hk2p : 0<k2 := by by_contra! h; simp [show k2=0 by omega] at hk2;omega
  have h3 : 1≤(3:Nat)^h := by exact Nat.succ_le_iff.mpr (by positivity)
  obtain ⟨A,hA⟩ := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heA : 3^h=1+P*A := by omega
  have hm1 := lattice63 p q a b c1 d1 t1 u1 h k1 A hp.pos (by omega) hbd1 hx hy1 hk1 heA
  have hm2 := lattice63 p q a b c2 d2 t2 u2 h k2 A hp.pos (by omega) hbd2 hx hy2 hk2 heA
  have hle1 : k1≤h*k1 := Nat.le_mul_of_pos_left _ hh
  have hle2 : k2≤h*k2 := Nat.le_mul_of_pos_left _ hh
  have hkb1 : k1<2*p := by omega
  have hkb2 : k2<2*p := by omega
  have hu1 : u1<p := by omega
  have hu2 : u2<p := by omega
  have hPbig : 2*p*p<P := by
    unfold P
    have H0 : 2*p<p*p := Nat.mul_lt_mul_of_pos_right (by omega : 2<p) hp.pos
    have H : 2*p*p<p^3 := by
      have hh := Nat.mul_lt_mul_of_pos_right H0 hp.pos
      simpa [pow_succ,pow_two] using hh
    exact H.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
  have hbound1 : k2*u1<P := (Nat.mul_lt_mul_of_lt_of_le hkb2 hu1.le (by omega)).trans hPbig
  have hbound2 : k1*u2<P := (Nat.mul_lt_mul_of_lt_of_le hkb1 hu2.le (by omega)).trans hPbig
  have hc1 : k1.Coprime u1 := hcop1.coprime_dvd_left ⟨h,by rw [hk1,mul_comm]⟩
  have hc2 : k2.Coprime u2 := hcop2.coprime_dvd_left ⟨h,by rw [hk2,mul_comm]⟩
  have hcp : P.Coprime (2^a) := by
    unfold P
    exact (Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega))).pow _ _
  obtain ⟨heqk,hequ⟩ := uniqueSmallFraction63 P (2^a) A k1 k2 u1 u2 hcp hk1p hk2p hc1 hc2 hbound1 hbound2 hm1 hm2
  rw [heqk] at hk1
  omega

/-- Uniqueness of c,d from the same pure prime factorization. -/
theorem uniquePowers63 (p c1 c2 d1 d2 : Nat) (hp : p.Prime) (hp5 : 5≤p)
    (h : 2^c1*p^d1=2^c2*p^d2) : c1=c2 ∧ d1=d2 := by
  have H := congrArg Nat.factorization h
  simp only [Nat.factorization_mul (show 2^c1≠0 by positivity) (show p^d1≠0 by positivity),
    Nat.factorization_mul (show 2^c2≠0 by positivity) (show p^d2≠0 by positivity),
    Nat.Prime.factorization_pow Nat.prime_two,Nat.Prime.factorization_pow hp] at H
  have h2 := congrArg (fun F : Nat →₀ Nat => F 2) H
  have hP := congrArg (fun F : Nat →₀ Nat => F p) H
  have hp2 : p≠2 := by omega
  simp [Finsupp.add_apply,Finsupp.single_apply,hp2,Ne.symm hp2] at h2 hP
  exact ⟨h2,hP⟩

/-- Entire completion from three variables, given all inherited strip
    conditions. No abc, Matveev or external theorem is needed. -/
theorem uniqueCompletion63 (p a b q1 q2 c1 c2 d1 d2 t1 t2 u1 u2 : Nat)
    (hp : p.Prime) (hp5 : 5≤p) (hb : 6≤b)
    (hbd1 : 2*b≤d1) (hbd2 : 2*b≤d2)
    (htu1 : 2*u1<t1) (htu2 : 2*u2<t2) (ht1 : t1<2*p) (ht2 : t2<2*p)
    (hcop1 : (t1-u1).Coprime u1) (hcop2 : (t2-u2).Coprime u2)
    (hx1 : 2^a*p^b+1=3*q1) (hx2 : 2^a*p^b+1=3*q2)
    (hy1 : 2^c1*p^d1+1=3^t1*q1^u1)
    (hy2 : 2^c2*p^d2+1=3^t2*q2^u2) :
    q1=q2 ∧ c1=c2 ∧ d1=d2 ∧ t1=t2 ∧ u1=u2 := by
  have hq : q1=q2 := by omega
  subst q2
  obtain ⟨ht,hu⟩ := uniqueShift63 p q1 a b c1 c2 d1 d2 t1 t2 u1 u2
    hp hp5 hb hbd1 hbd2 htu1 htu2 ht1 ht2 hcop1 hcop2 hx1 hy1 hy2
  subst t2
  subst u2
  have H : 2^c1*p^d1=2^c2*p^d2 := by omega
  obtain ⟨hc,hd⟩ := uniquePowers63 p c1 c2 d1 d2 hp hp5 H
  exact ⟨rfl,hc,hd,rfl,rfl⟩

#print axioms Stage63.order63
#print axioms Stage63.lattice63
#print axioms Stage63.uniqueSmallFraction63
#print axioms Stage63.uniqueShift63
#print axioms Stage63.uniqueCompletion63
end Stage63
