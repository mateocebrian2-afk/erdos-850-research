import Signed82
import Smooth82
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace Stage82
open Cubic850
set_option maxHeartbeats 2600000

/-- The dyadic shift modulo 64 selects the prime modulo 8.
    Together with the equation modulo 3 this gives a class modulo 24. -/
theorem mod24_82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hca : c<a) (ha : a%6=1) (ht : (t-3)%1680=1678) : p%24=7 := by
  obtain ⟨hc3,hp3⟩ := cThree82 h hca (by omega)
  obtain ⟨hp,hq,h5,h11,ha3,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := h
  obtain ⟨hr1,hdo,_⟩ := algebraic_reduction hp hq h5 h11 ha3 hc h6 hb
    (by omega) hr (by omega) hu ho hx hy
  rw [hr1,pow_one] at hx
  rw [hc3] at hy
  have he : 3^(t-3)*(2^a*p^6+1)^3=2^3*p^d+1 := by
    rw [hx,hy,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]
  have heX : 1 ≡ 2^a*p^6+1 [MOD 64] := by
    rw [Nat.modEq_iff_dvd' (by omega : 1 ≤ 2^a*p^6+1), Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 6≤a by omega)) _
  have heT : 3^(t-3) ≡ 57 [MOD 64] := by
    let m := (t-3)/16
    have H := (show 3^14 ≡ 57 [MOD 64] by decide).mul
      ((show 3^16 ≡ 1 [MOD 64] by decide).pow m)
    rw [one_pow,mul_one,←pow_mul,←pow_add,show 14+16*m=t-3 by unfold m; omega] at H
    exact H
  have hh : 2^3*p^d+1 ≡ 57 [MOD 64] := by
    rw [←he]
    simpa using heT.mul (heX.symm.pow 3)
  have h8 : p^d ≡ 7 [MOD 8] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : (8:ℕ)≠0)
    exact Nat.ModEq.add_right_cancel' 1 hh
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hs : p^2 ≡ 1 [MOD 8] := by
    have hp8 : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    rcases hp8 with h8|h8|h8|h8 <;> rw [h8]
  obtain ⟨n,hn⟩ := hdo
  have hdp : p^d ≡ p [MOD 8] := by
    rw [hn,pow_succ,pow_mul]
    simpa using (hs.pow n).mul_right p
  have hp8 : p%8=7 := hdp.symm.trans h8
  omega

/-- Euler's criterion fixes the negative sign at the first period of 9. -/
private theorem notOne82 {p n : ℕ} (hp : p.Prime) (h7 : p%24=7)
    (hd : 2*n ∣ p-1) : (3:ZMod p)^n ≠ 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (2<p) := ⟨by omega⟩
  have h3 : p%3=1 := by omega
  have hs : legendreSym p 3 = -1 := by
    rw [(by rfl : (3 : ℤ) = (3 : ℕ)),
        legendreSym.quadratic_reciprocity_three_mod_four (by decide) (by omega : p%4=3),
        legendreSym.mod]
    rw_mod_cast [h3]
    simp
  have H := legendreSym.eq_pow p 3
  rw [hs] at H
  push_cast at H
  intro hn
  obtain ⟨m,hm⟩ := hd
  rw [mul_assoc] at hm
  have hp2 : p/2=n*m := by omega
  rw [hp2,pow_mul,hn,one_pow] at H
  exact ZMod.neg_one_ne_one H

theorem plus82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (ha : a%6=1) (ht : (t-3)%1680=1678) :
    p%24=7 ∧ p^6 ∣ 3^(halfOrder82 p)+1 ∧ orderOf (3:ZMod p)=2*halfOrder82 p := by
  have h7 := mod24_82 h hca ha ht
  obtain ⟨_,j,_,_,_,hg,_,_,hdiv,_⟩ := signed82 h hpmin hca
  have hpos := (familyPeriod82 h hpmin hca).1
  have hp := h.1
  let n := halfOrder82 p
  have hdp : 2*n ∣ p-1 := dvd_trans ⟨j,hg⟩ (Nat.gcd_dvd_right (t-3) (p-1))
  have hne := notOne82 hp h7 hdp
  have hs : (3:ZMod p)^2=9 := by norm_num
  have hgt : 1<3^n := Nat.one_lt_pow (by exact hpos.ne') (by decide)
  have hminus : ¬ p ∣ 3^n-1 := by
    intro hm
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hgt.le,
      Nat.cast_pow, Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at hm
    exact hne hm
  have hprod : p^6 ∣ (3^n-1)*(3^n+1) := by
    have H : (3^n-1)*(3^n+1) = (3^n)^2-1 := by
      have hh := congrArg (fun z : ℕ => z * (3^n+1)) (Nat.sub_add_cancel hgt.le)
      dsimp at hh
      exact (Nat.sub_eq_of_eq_add (by nlinarith only [hh])).symm
    rw [H,←pow_mul,mul_comm n 2,pow_mul,show (3:ℕ)^2=9 by decide]
    exact hdiv
  refine ⟨h7,((hp.coprime_iff_not_dvd.mpr hminus).pow_left 6).dvd_of_dvd_mul_left hprod,?_⟩
  let v := orderOf (3:ZMod p)
  have h2 : v ∣ 2*n := orderOf_dvd_of_pow_eq_one (by
    rw [pow_mul,hs]
    exact pow_orderOf_eq_one _)
  have hd : n ∣ v := by
    unfold n halfOrder82
    apply orderOf_dvd_of_pow_eq_one
    rw [←hs,←pow_mul,mul_comm 2 v,pow_mul,show (3:ZMod p)^v=1 from pow_orderOf_eq_one _,one_pow]
  have hv : 0<v := Nat.pos_of_ne_zero (by
    intro he
    rw [he,zero_dvd_iff] at h2
    unfold n at h2
    omega)
  have hve : v ≠ n := by
    intro he
    apply hne
    rw [←he]
    exact pow_orderOf_eq_one _
  have hl : 2*n ≤ v := by
    obtain ⟨i,hi⟩ := hd
    have hi2 : 2 ≤ i := by
      by_contra! hi'
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · rw [mul_zero] at hi
        omega
      · rw [mul_one] at hi
        omega
    rw [mul_comm 2 n,hi]
    exact Nat.mul_le_mul_left n hi2
  exact le_antisymm (Nat.le_of_dvd (by omega) h2) hl

end Stage82

#print axioms Stage82.mod24_82
#print axioms Stage82.plus82
