import Normalize65
import DetValuations65
namespace Stage65
set_option maxHeartbeats 0

/-- Two mutually dividing positive consecutive-side candidates are equal.
    The M>1 hypothesis matters: otherwise A | M-1 is vacuous. -/
theorem mutual65 (A M : Nat) (hA : 0<A) (hM : 1<M)
    (h1 : A∣M-1) (h2 : M∣A+1) : A+1=M := by
  have H := Nat.le_of_dvd (by omega : 0<M-1) h1
  have H' := Nat.le_of_dvd (by omega : 0<A+1) h2
  omega

/-- Joint p/q certificate: four modular tests and two cheap signs,
    together with the normalized identity, suffice for the exact
    original right equation. We do not assume any real height comparison. -/
theorem jointCertificate65 (p q a b c d t u B D J : Nat)
    (hp : p.Prime) (hp5 : 5≤p) (hq : q.Prime) (hq11 : 11≤q)
    (hB : 0<B) (hBe : 2∣B) (hBq : B<q) (hc : 3≤c)
    (ht : 0<t) (hu : 0<u)
    (hJ : J+c*B=a*D) (hrel : d*B=b*D)
    (hSignQ : q∣2^c*p^d+1) (hSign3 : 3∣2^c*p^d+1)
    (hpTest : p^d∣3^t*q^u-1) (h2Test : 2^c∣3^t*q^u-1)
    (hqTest : q^u∣(2^a*p^b)^D-2^J)
    (h3Test : 3^(t+padicValNat 3 B)∣(2^a*p^b)^D-2^J) :
    2^c*p^d+1=3^t*q^u := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Y := 2^c*p^d
  let X := 2^a*p^b
  let Delta := X^D-2^J
  let M := 3^t*q^u
  have hY : 1<Y := by
    unfold Y
    have H : 1<2^c := Nat.one_lt_pow (by omega : c≠0) (by decide)
    exact H.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
  have hM : 1<M := by
    unfold M
    have H : 1<3^t := Nat.one_lt_pow ht.ne' (by decide)
    exact H.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  have HM : 2^J*Y^B=X^D := mixed65 p a b c d B D J hJ hrel
  have hDelta : 0<Delta := (deltaIdentity65 X Y B D J hY hB HM).1
  have hVq := deltaVal65 q X Y B D J hq (by omega) hY hB hBe hSignQ HM
  have hV3 := deltaVal65 3 X Y B D J Nat.prime_three (by decide) hY hB hBe hSign3 HM
  have hnqB : ¬q∣B := fun H => (not_le_of_gt hBq) (Nat.le_of_dvd hB H)
  rw [padicValNat.eq_zero_of_not_dvd hnqB,add_zero] at hVq
  have Hq := (padicValNat_dvd_iff_le hDelta.ne').mp hqTest
  have H3 := (padicValNat_dvd_iff_le hDelta.ne').mp h3Test
  change _≤padicValNat q Delta at Hq
  change _≤padicValNat 3 Delta at H3
  change padicValNat q Delta=_ at hVq
  change padicValNat 3 Delta=_ at hV3
  rw [hVq] at Hq
  rw [hV3] at H3
  have hY0 : Y+1≠0 := by omega
  have hqY : q^u∣Y+1 := (padicValNat_dvd_iff_le hY0).mpr Hq
  have h3Y : 3^t∣Y+1 := (padicValNat_dvd_iff_le hY0).mpr (by omega)
  have hq3 : q.Coprime 3 := hq.coprime_iff_not_dvd.mpr (fun H => by
    have := Nat.le_of_dvd (by decide : 0<3) H; omega)
  have hMY : M∣Y+1 := (hq3.symm.pow t u).mul_dvd_of_dvd_of_dvd h3Y hqY
  have hp2 := Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega))
  have hYM : Y∣M-1 := (hp2.symm.pow c d).mul_dvd_of_dvd_of_dvd h2Test hpTest
  exact mutual65 Y M (by omega) hM hYM hMY

/-- Necessity plus sufficiency gives a genuine arithmetic equivalence,
    not just a collection of local necessary conditions. -/
theorem jointIff65 (p q a b c d t u B D J : Nat)
    (hp : p.Prime) (hp5 : 5≤p) (hq : q.Prime) (hq11 : 11≤q)
    (hB : 0<B) (hBe : 2∣B) (hBq : B<q) (hc : 3≤c)
    (ht : 0<t) (hu : 0<u)
    (hJ : J+c*B=a*D) (hrel : d*B=b*D) :
    2^c*p^d+1=3^t*q^u ↔
      (q∣2^c*p^d+1) ∧ (3∣2^c*p^d+1) ∧
      (p^d∣3^t*q^u-1) ∧ (2^c∣3^t*q^u-1) ∧
      (q^u∣(2^a*p^b)^D-2^J) ∧
      (3^(t+padicValNat 3 B)∣(2^a*p^b)^D-2^J) := by
  constructor
  · intro H
    letI : Fact q.Prime := ⟨hq⟩
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have HF : 3^t*q^u-1=2^c*p^d := by omega
    have hY : 1<2^c*p^d := by
      have hh : 1<2^c := Nat.one_lt_pow (by omega : c≠0) (by decide)
      exact hh.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
    have hDelta := (deltaIdentity65 (2^a*p^b) (2^c*p^d) B D J hY hB
      (mixed65 p a b c d B D J hJ hrel)).1
    obtain ⟨Hq,H3⟩ := originalVals65 p q a b c d t u B D J hp5 hq hq11 hB hBe hBq hc ht hu hJ hrel H
    refine ⟨?_,?_,?_,?_,(padicValNat_dvd_iff_le hDelta.ne').mpr (by omega),
      (padicValNat_dvd_iff_le hDelta.ne').mpr (by omega)⟩
    · rw [H]; exact dvd_mul_of_dvd_right (dvd_pow_self q hu.ne') _
    · rw [H]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 ht.ne') _
    · rw [HF]; exact dvd_mul_left _ _
    · rw [HF]; exact dvd_mul_right _ _
  · rintro ⟨hQ,h3,hd,h2,hQt,h3t⟩
    exact jointCertificate65 p q a b c d t u B D J hp hp5 hq hq11 hB hBe hBq hc ht hu hJ hrel hQ h3 hd h2 hQt h3t

/-- The two projectors meet in an exact reconstruction of all remaining
    parameters from the q-side determinant pair. The p-side recovery
    must return these same shifts. -/
theorem reconstructedAll65 (p q a b c d t u g B D J : Nat)
    (hp : 5≤p) (hq : q.Prime) (hq11 : 11≤q)
    (hg : 0<g) (hB : 0<B) (hBe : 2∣B) (hBq : B<q)
    (hc : 3≤c) (ht : 0<t) (hu : 0<u)
    (hb : b=g*B) (hd : d=g*D) (hcd : c.Coprime d)
    (hJ : J+c*B=a*D)
    (hy : 2^c*p^d+1=3^t*q^u) :
    let E := a*D-J
    let B' := b.gcd E
    let g' := b/B'
    let Delta := (2^a*p^b)^D-2^J
    B'=B ∧ g'=g ∧ E/B'=c ∧ g'*D=d ∧
      padicValNat q Delta=u ∧ padicValNat 3 Delta-padicValNat 3 B'=t := by
  obtain ⟨hB',hg',hc',hd'⟩ := recoverTuple65 a b c d g B D J hg hB hb hd hcd hJ
  have hrel : d*B=b*D := by rw [hb,hd]; ring
  obtain ⟨Hq,H3⟩ := originalVals65 p q a b c d t u B D J hp hq hq11 hB hBe hBq hc ht hu hJ hrel hy
  dsimp only
  refine ⟨hB',hg',hc',hd',Hq,?_⟩
  rw [hB',H3]
  omega

#print axioms Stage65.mutual65
#print axioms Stage65.jointCertificate65
#print axioms Stage65.jointIff65
#print axioms Stage65.reconstructedAll65
end Stage65
