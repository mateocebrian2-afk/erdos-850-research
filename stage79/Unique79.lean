import Main79
import Spacing63

namespace Stage79
open Cubic850 Stage63
set_option maxHeartbeats 2400000

private theorem fixedData79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    p.Prime ∧ 6≤b ∧ 2*b≤d ∧ 0<u ∧ 2*u<t ∧ t<p ∧
    Nat.Coprime (t-u) u ∧ r=1 ∧ 2^a*p^b+1=3*q ∧ 2^c*p^d+1=3^t*q^u := by
  have htbound := (shift79 h hpmin hca).2.1
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  have hbd := (extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca).2.1
  obtain ⟨hr1,_,_,hcop,_⟩ := algebraic_reduction hp hq h5 h11 ha hc h6 hb
    (by omega) hr (by omega) hu ho hx hy
  rw [hr1,pow_one] at hx
  exact ⟨hp,Nat.le_of_dvd hb h6,(Nat.mul_le_mul_right b (show 2≤u+2 by omega)).trans hbd.le,
    by omega,ht,lt_of_le_of_lt (show t≤(670*t)^2 by nlinarith) htbound,
    (Nat.coprime_sub_self_left (by omega)).mpr hcop,hr1,hx,hy⟩

/-- Keeping a fixed makes the scale in the first-digit comparison equal
    to one. The order and its first digit are common to both solutions. -/
private theorem sameShift79 {p q a b c d t u c' d' t' u' : ℕ}
    (hp : p.Prime) (hp5 : 5≤p) (hb : 6≤b)
    (hbd : 2*b≤d) (hbd' : 2*b≤d') (hu : 0<u) (hu' : 0<u')
    (ht : 2*u<t) (ht' : 2*u'<t') (htp : t<p) (htp' : t'<p)
    (hcop : Nat.Coprime (t-u) u) (hcop' : Nat.Coprime (t'-u') u')
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hy' : 2^c'*p^d'+1=3^t'*q^u') :
    t=t' ∧ u=u' := by
  have hmod := shiftMod63 p q a b c d t u (by omega) (by omega) hx hy
  have hmod' := shiftMod63 p q a b c' d' t' u' (by omega) (by omega) hx hy'
  obtain ⟨h,hh,hm,hall⟩ := order63 (p^b) (t-u) (by omega) hmod
  obtain ⟨k,hk⟩ := hall (t-u) hmod
  obtain ⟨k',hk'⟩ := hall (t'-u') hmod'
  have h3 : 1≤(3:ℕ)^h := Nat.succ_le_iff.mpr (by positivity)
  obtain ⟨A,hA⟩ := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heA : 3^h=1+p^b*A := by omega
  have hm1 := lattice63 p q a b c d t u h k A hp.pos (by omega) hbd hx hy hk heA
  have hm2 := lattice63 p q a b c' d' t' u' h k' A hp.pos (by omega) hbd' hx hy' hk' heA
  have hle : k≤h*k := Nat.le_mul_of_pos_left _ hh
  have hle' : k'≤h*k' := Nat.le_mul_of_pos_left _ hh
  have hbb : p*p≤p^b := by
    rw [←pow_two]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hbound : k'*u<p^b :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (show k'<p by omega)
      (show u≤p by omega) hp.pos) hbb
  have hbound' : k*u'*1<p^b := by
    rw [mul_one]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (show k<p by omega)
      (show u'≤p by omega) hp.pos) hbb
  have hc : k.Coprime u := hcop.coprime_dvd_left ⟨h,by rw [hk,mul_comm]⟩
  have hc' : k'.Coprime u' := hcop'.coprime_dvd_left ⟨h,by rw [hk',mul_comm]⟩
  have hp2 := Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega))
  obtain ⟨heu,hek⟩ := nearbyFractions63 (p^b) (2^a) A 1 k k' u u'
    (hp2.pow _ _) (by simp) hu hc hc' hbound hbound' hm1 (by simpa using hm2)
  rw [mul_one] at hek
  rw [hek] at hk'
  exact ⟨by omega,heu⟩

private theorem samePowers79 {p c d c' d' : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (he : 2^c*p^d=2^c'*p^d') : c=c' ∧ d=d' := by
  have h2p := (Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega))).symm
  have hv : 2^c ∣ 2^c' := (h2p.pow c d').dvd_of_dvd_mul_right
    (by rw [←he]; exact dvd_mul_right _ _)
  have hv' : 2^c' ∣ 2^c := (h2p.pow c' d).dvd_of_dvd_mul_right
    (by rw [he]; exact dvd_mul_right _ _)
  have hc : c=c' := Nat.pow_right_injective (by decide : 2≤2) (Nat.dvd_antisymm hv hv')
  rw [hc] at he
  exact ⟨hc,Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left (by positivity) he)⟩

/-- For a fixed prime p above the cutoff and a fixed first binary
    exponent a, the branch c < a contains at most one tuple. -/
theorem unique79 {p q a b c d t u r q' b' c' d' t' u' r' : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (h' : (p,q',a,b',c',d',t',u',r') ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hca' : c'<a) :
    b=b' ∧ q=q' ∧ t=t' ∧ u=u' ∧ c=c' ∧ d=d' ∧ r=r' := by
  have heb : b=b' := (valuations79 h hpmin hca).1.symm.trans (valuations79 h' hpmin hca').1
  subst b'
  obtain ⟨hp,hb,hbd,hu,ht,htp,hcop,hr,hx,hy⟩ := fixedData79 h hpmin hca
  obtain ⟨_,_,hbd',hu',ht',htp',hcop',hr',hx',hy'⟩ := fixedData79 h' hpmin hca'
  have heq : q=q' := Nat.eq_of_mul_eq_mul_left (by decide : 0<3) (hx.symm.trans hx')
  subst q'
  obtain ⟨het,heu⟩ := sameShift79 hp (by omega) hb hbd hbd' hu hu' ht ht' htp htp'
    hcop hcop' hx hy hy'
  rw [←het,←heu] at hy'
  obtain ⟨hec,hed⟩ := samePowers79 hp (by omega) (Nat.add_right_cancel (hy.trans hy'.symm))
  exact ⟨rfl,rfl,het,heu,hec,hed,hr.trans hr'.symm⟩

end Stage79

#print axioms Stage79.unique79
