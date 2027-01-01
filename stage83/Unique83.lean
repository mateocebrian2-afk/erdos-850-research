import Unique79

namespace Stage83
open Cubic850 Stage79

private theorem fourDiff83 {x y m : ℕ} (hxy : x < y)
    (h : 4^x ≡ 4^y [MOD 3^m]) : x ≡ y [MOD 3^(m-1)] := by
  have he : 4^x*1 ≡ 4^x*4^(y-x) [MOD 3^m] := by
    rw [mul_one, ← pow_add, Nat.add_sub_of_le hxy.le]
    exact h
  have h1 := he.cancel_left_of_coprime ((show Nat.Coprime 3 4 by decide).pow m x)
  have hn := Nat.sub_ne_zero_of_lt hxy
  have h4 := Nat.one_lt_pow hn (by decide : (1:ℕ)<4)
  have hval := padicValNat.pow_sub_pow (show Odd (3:ℕ) from ⟨1,rfl⟩)
    (by decide : (1:ℕ)<4) (by decide) (by decide) hn
  rw [one_pow, show (4:ℕ)-1=3 by decide, padicValNat_self] at hval
  rw [Nat.modEq_iff_dvd' h4.le, padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt h4),
      hval] at h1
  rw [Nat.modEq_iff_dvd' hxy.le, padicValNat_dvd_iff_le hn]
  omega

private theorem evenPower83 {p c d m : ℕ} (h : 3^m ∣ 2^c*p^d+1) (e : ℕ) :
    4^(c*e)*p^(2*(d*e)) ≡ 1 [MOD 3^m] := by
  let X := 2^c*p^d
  have h0 : X+1 ≡ 0 [MOD 3^m] := Nat.modEq_zero_iff_dvd.mpr h
  have hs : X^2 ≡ 1 [MOD 3^m] := by
    apply Nat.ModEq.add_right_cancel' X
    rw [add_comm 1 X]
    exact (show X^2+X ≡ 0 [MOD 3^m] by
      simpa only [add_mul, one_mul, zero_mul, pow_two] using h0.mul_right X).trans h0.symm
  have hx : X^(2*e) = 4^(c*e)*p^(2*(d*e)) := by
    unfold X
    rw [mul_pow, ← pow_mul, ← pow_mul, show (4:ℕ)=2^2 by decide, ← pow_mul,
      mul_left_comm c 2 e, mul_left_comm d 2 e]
  rw [← hx, pow_mul]
  simpa only [one_pow] using hs.pow e

/-- Two ternary congruences at a common prime give a congruence of the
    cross products, with a loss of only one power of 3. -/
theorem cross83 {p c d c' d' m : ℕ} (hp : Nat.Coprime 3 p)
    (h : 3^m ∣ 2^c*p^d+1) (h' : 3^m ∣ 2^c'*p^d'+1) :
    c*d' ≡ c'*d [MOD 3^(m-1)] := by
  have h2 := evenPower83 h' d
  rw [mul_comm d' d] at h2
  have he := ((evenPower83 h d').trans h2.symm).cancel_right_of_coprime
    (hp.pow m (2*(d*d')))
  rcases lt_trichotomy (c*d') (c'*d) with hlt | heq | hgt
  · exact fourDiff83 hlt he
  · rw [heq]
  · exact (fourDiff83 hgt he.symm).symm

/-- If the cross products fit in the reduced modulus, the two primitive
    exponent pairs are identical. -/
theorem primitivePair83 {p c d c' d' m : ℕ} (hp : Nat.Coprime 3 p)
    (h : 3^m ∣ 2^c*p^d+1) (h' : 3^m ∣ 2^c'*p^d'+1)
    (hc : 0 < c) (hcd : c.Coprime d) (hcd' : c'.Coprime d')
    (hl : c*d' < 3^(m-1)) (hl' : c'*d < 3^(m-1)) :
    c=c' ∧ d=d' := by
  have he := cross83 hp h h'
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] at he
  have hdiv : c ∣ c' := hcd.dvd_of_dvd_mul_right (by rw [← he]; exact dvd_mul_right _ _)
  have hdiv' : c' ∣ c := hcd'.dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_right _ _)
  have hec := Nat.dvd_antisymm hdiv hdiv'
  rw [← hec] at he
  exact ⟨hec, Nat.eq_of_mul_eq_mul_left hc he.symm⟩

private theorem fixedData83 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    p.Prime ∧ q.Prime ∧ 11 ≤ q ∧ 0 < u ∧ 0 < c ∧ c < p ∧ d < p ∧
    p^2 < 3^(t-1) ∧ c.Coprime d ∧ 2^a*p^b+1=3*q ∧ 2^c*p^d+1=3^t*q^u := by
  obtain ⟨ht2,hc2⟩ := (shift79 h hpmin hca).2
  obtain ⟨k,hk,_,_,hscale⟩ := divisor79 h hca
    ((show t ≤ (670*t)^2 by nlinarith).trans_lt ht2)
  have hd100 := power79 h hpmin hca
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := h
  obtain ⟨hr1,_,hcd,_⟩ := positive_core hp hq h5 h11 ha hc h6 hb
    (by omega) hr hu ho htu hx hy
  rw [hr1,pow_one] at hx
  have hcp : c < p := c.lt_two_pow_self.trans_le
    ((show 2^c ≤ (167*2^c)^2 by nlinarith).trans hc2.le)
  have hdp : d < p := by
    by_contra! hle
    exact hd100.not_ge ((Nat.pow_le_pow_right hp.pos (show 83 ≤ 100 by decide)).trans
      (Nat.pow_le_pow_left hle 100))
  have hs : p^2 < 3^(t-1) := by
    have hbk : 2 ≤ 2*b*k := (show 2 ≤ 2*b by omega).trans (Nat.le_mul_of_pos_right _ hk)
    exact (Nat.pow_le_pow_right hp.pos hbk).trans_lt
      (hscale.trans_le (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : t-u ≤ t-1)))
  exact ⟨hp,hq,h11,by omega,by omega,hcp,hdp,hs,hcd,hx,hy⟩

/-- On the branch c < a, the prime p alone determines the entire tuple.
    No ordering or equality of the initial binary exponents is assumed. -/
theorem unique83 {p q a b c d t u r q' a' b' c' d' t' u' r' : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (h' : (p,q',a',b',c',d',t',u',r') ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hca' : c'<a') :
    a=a' ∧ b=b' ∧ q=q' ∧ t=t' ∧ u=u' ∧ c=c' ∧ d=d' ∧ r=r' := by
  obtain ⟨hp,hq,h11,hu,hc,hcp,hdp,hs,hcd,hx,hy⟩ := fixedData83 h hpmin hca
  obtain ⟨_,hq',_,_,_,hcp',hdp',hs',hcd',hx',hy'⟩ := fixedData83 h' hpmin hca'
  let m := min t t'
  have hm : p^2 < 3^(m-1) := by
    rcases le_total t t' with hle|hle
    · simpa only [m, min_eq_left hle] using hs
    · simpa only [m, min_eq_right hle] using hs'
  have h3p : Nat.Coprime 3 p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p))).symm
  have h1 : 3^m ∣ 2^c*p^d+1 := by
    rw [hy]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (min_le_left _ _)) _
  have h2 : 3^m ∣ 2^c'*p^d'+1 := by
    rw [hy']
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (min_le_right _ _)) _
  rw [pow_two] at hm
  obtain ⟨hec,hed⟩ := primitivePair83 h3p h1 h2 hc hcd hcd'
    ((Nat.mul_lt_mul_of_lt_of_le hcp hdp'.le hp.pos).trans hm)
    ((Nat.mul_lt_mul_of_lt_of_le hcp' hdp.le hp.pos).trans hm)
  have heq : q=q' := by
    have hdiv : q ∣ 3^t'*q'^u' := by
      rw [← hy', ← hec, ← hed, hy]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ hu.ne') _
    have hn : ¬ q ∣ 3^t' := fun hh =>
      Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < q) (hq.dvd_of_dvd_pow hh)
    exact (Nat.prime_dvd_prime_iff_eq hq hq').mp
      (hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hdiv).resolve_left hn))
  have heb : b=b' := (valuations79 h hpmin hca).1.symm.trans (valuations79 h' hpmin hca').1
  rw [← heq, ← heb] at hx'
  have hea : a=a' := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_right_cancel (hx.trans hx'.symm)))
  subst a'
  exact ⟨rfl, unique79 h h' hpmin hca hca'⟩

end Stage83

#print axioms Stage83.cross83
#print axioms Stage83.primitivePair83
#print axioms Stage83.unique83
