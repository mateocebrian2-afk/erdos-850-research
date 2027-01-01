import Main79

namespace Stage82
open Cubic850 Stage79
set_option maxHeartbeats 2300000

/-- Least exponent h for which 3^h is a signed unit ±1 modulo p. -/
noncomputable def halfOrder82 (p : ℕ) := orderOf (9 : ZMod p)

/-- Recover the full p-power precision at the minimal signed period. -/
theorem period82 {p b g : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hb : 0<b)
    (hg : 0<g) (hgP : g<p) (he : 2 ∣ g) (hdiv : p^b ∣ 3^g-1) :
    0<halfOrder82 p ∧ halfOrder82 p ∣ g/2 ∧ p^b ∣ 9^(halfOrder82 p)-1 ∧
    p^b<3^(halfOrder82 p) := by
  letI : Fact p.Prime := ⟨hp⟩
  let h := halfOrder82 p
  have heq : 9^(g/2)=3^g := by
    rw [show (9:ℕ)=3^2 by decide, ←pow_mul, Nat.mul_div_cancel' he]
  have h9 : p ∣ 9^(g/2)-1 := by
    rw [heq]
    exact (dvd_pow_self _ hb.ne').trans hdiv
  have hmod : (9:ZMod p)^(g/2)=1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ)≤9)),
      Nat.cast_pow, Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at h9
    exact h9
  have hd : h ∣ g/2 := orderOf_dvd_of_pow_eq_one hmod
  have h0 : 0<h := by
    by_contra! hsmall
    rw [show h=0 by omega, zero_dvd_iff] at hd
    omega
  have hH : (9:ZMod p)^h=1 := pow_orderOf_eq_one _
  have hgt := Nat.one_lt_pow h0.ne' (by decide : (1:ℕ)<9)
  have hl : p ∣ 9^h-1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub hgt.le,Nat.cast_pow,
        Nat.cast_ofNat,Nat.cast_one,sub_eq_zero]
    exact hH
  obtain ⟨m,hm⟩ := hd
  have hm0 : 0<m := by
    by_contra! hsmall
    rw [show m=0 by omega,mul_zero] at hm
    omega
  have hmP : m<p := (Nat.le_mul_of_pos_left m h0).trans_lt (by omega)
  have hpm : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt hm0 hmP
  have hn : ¬ p ∣ 9^h := by
    intro hh
    have H := Nat.dvd_sub hh hl
    have hn' : 9^h-(9^h-1)=1 := by omega
    rw [hn'] at H
    exact hp.not_dvd_one H
  have hv := padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) hgt hl hn hm0.ne'
  rw [one_pow, ←pow_mul, ←hm, heq, padicValNat.eq_zero_of_not_dvd hpm,add_zero] at hv
  have hpow : p^b ∣ 9^h-1 := by
    rw [padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hgt),←hv]
    exact (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt
      (Nat.one_lt_pow hg.ne' (by decide : (1:ℕ)<3)))).mp hdiv
  have hpow3 : p^b ∣ 3^(2*h+1-1)-1 := by
    rw [Nat.add_sub_cancel,pow_mul,show (3:ℕ)^2=9 by decide]
    exact hpow
  have hhalf := prime_half hp hp5 (show 3≤2*h+1 by omega)
    (Nat.odd_iff.mpr (by omega)) hpow3
  rw [show (2*h+1-1)/2=h by omega] at hhalf
  exact ⟨h0,⟨m,hm⟩,hpow,hhalf⟩

theorem familyPeriod82 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    0<halfOrder82 p ∧ halfOrder82 p ∣ Nat.gcd (t-u) (p-1)/2 ∧
    p^b ∣ 9^(halfOrder82 p)-1 ∧ p^b<3^(halfOrder82 p) := by
  have hdiv := (valuations79 h hpmin hca).2.2
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,_,hto,_⟩ := algebraic_reduction hp hq h5 h11 ha hc h6 hb
    (by omega) hr (by omega) hu ho hx hy
  have hg : 0<Nat.gcd (t-u) (p-1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgP := (Nat.le_of_dvd (show 0<p-1 by omega) (Nat.gcd_dvd_right (t-u) (p-1))).trans_lt
    (show p-1<p by omega)
  have he : 2 ∣ Nat.gcd (t-u) (p-1) := by
    have huodd := Nat.odd_iff.mp ho
    have htodd := Nat.odd_iff.mp hto
    have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact Nat.dvd_gcd (by omega) (by omega)
  exact period82 hp h5 hb hg hgP he hdiv

end Stage82

#print axioms Stage82.period82
#print axioms Stage82.familyPeriod82
