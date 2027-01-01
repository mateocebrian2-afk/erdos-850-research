import FourFactor84
import Extremos21
import RecoverShift63

namespace Stage84
open Cubic850 Stage63
set_option maxHeartbeats 1800000

/-- An even shift of exact 2-adic valuation two and a nonsquare
    3 exclude p = 1 modulo 8, by Euler's criterion. -/
theorem fourEuler84 {p T : ℕ} (hp : p.Prime) (hp3 : p%3=2) (hp4 : p%4=1)
    (ht : T%8=4) (hper : 3^T ≡ 1 [MOD p]) : p%8=5 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (2<p) := ⟨by omega⟩
  have hs : legendreSym p 3 = -1 := by
    rw [(by rfl : (3:ℤ) = (3:ℕ)),
      ←legendreSym.quadratic_reciprocity_one_mod_four hp4 (by decide),legendreSym.mod]
    rw_mod_cast [hp3]
    change legendreSym 3 2 = -1
    rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
    decide
  by_contra hn
  have h8 : p%8=1 := by omega
  have he := legendreSym.eq_pow p 3
  rw [hs] at he
  push_cast at he
  have hm := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hper
  push_cast at hm
  have H := congrArg (fun z : ZMod p => z^(T/4)) he
  dsimp at H
  have ho : Odd (T/4) := Nat.odd_iff.mpr (by omega)
  rw [ho.neg_one_pow,←pow_mul,
    show p/2*(T/4)=T*((p-1)/8) by
      conv => lhs; lhs; rw [show p/2=(p-1)/8*4 by omega]
      rw [mul_assoc,show 4*(T/4)=T by omega,mul_comm],
    pow_mul,hm,one_pow] at H
  exact ZMod.neg_one_ne_one H

private theorem residue128_84 {p a b : ℕ} (hp : Odd p) (hb : Even b)
    (ha : 5≤a) (ho : Odd a) :
    (a=5 ∧ 1+2^a*p^b ≡ 33 [MOD 128]) ∨ (7≤a ∧ 1+2^a*p^b ≡ 1 [MOD 128]) := by
  have ho' := Nat.odd_iff.mp ho
  by_cases h5 : a=5
  · have he : p^2 ≡ 1 [MOD 4] := by
      have hp' := Nat.odd_iff.mp hp
      unfold Nat.ModEq
      rw [Nat.pow_mod]
      rcases (show p%4=1 ∨ p%4=3 by omega) with h|h <;> rw [h]
    obtain ⟨s,hs⟩ := hb
    have hh : p^b ≡ 1 [MOD 4] := by
      rw [hs,←two_mul,pow_mul]
      simpa only [one_pow] using he.pow s
    exact Or.inl ⟨h5,by rw [h5]; exact (hh.mul_left' 32).add_left 1⟩
  · refine Or.inr ⟨by omega,?_⟩
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right 1 _),Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 7≤a by omega)) _

private theorem shift128_84 {T : ℕ} (ht : T%8=4) :
    (T%32=4 ∧ 3^T ≡ 81 [MOD 128]) ∨
    (T%32=12 ∧ 3^T ≡ 113 [MOD 128]) ∨
    (T%32=20 ∧ 3^T ≡ 17 [MOD 128]) ∨
    (T%32=28 ∧ 3^T ≡ 49 [MOD 128]) := by
  have h : 3^T ≡ 3^(T%32) [MOD 128] := by
    have H := (Nat.ModEq.refl (3^(T%32))).mul
      ((show 3^32 ≡ 1 [MOD 128] by decide).pow (T/32))
    rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at H
    exact H
  rcases (show T%32=4 ∨ T%32=12 ∨ T%32=20 ∨ T%32=28 by omega) with h'|h'|h'|h'
  · exact Or.inl ⟨h',h.trans (by rw [h']; decide)⟩
  · exact Or.inr (Or.inl ⟨h',h.trans (by rw [h']; decide)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h',h.trans (by rw [h']; decide)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h',h.trans (by rw [h']; decide)⟩))

/-- The cubic family with c = 4 admits at most the two indicated
    residues of the shift. Both statements are independent of any sieve. -/
theorem four84 {p q a b d t r : ℕ}
    (H : (p,q,a,b,4,d,t,3,r) ∈ Family850) :
    p%8=5 ∧ ((a=5 ∧ (t-3)%32=12) ∨ (7≤a ∧ (t-3)%32=4)) := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := H
  obtain ⟨hr1,hdo,_,_,ha5,hao,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  have hext := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho htu hx hy (by omega)
  have hbd : b<d := by have := hext.2.1; omega
  obtain ⟨_,_,_,_,_,_,_,_,htwo,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho htu hx hy
  rw [min_eq_right (by omega : 4≤a)] at htwo
  change 4 ∣ t-3 at htwo
  rw [hr1,pow_one] at hx
  have hpodd := hp.odd_of_ne_two (by omega)
  have hb2 : Even b := Nat.even_iff.mpr (by omega)
  have he : 3^(t-3)*(1+2^a*p^b)^3=16*p^d+1 := by
    rw [add_comm 1,hx,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]
    exact hy.symm
  have ht4 : (t-3)%8=4 := by
    by_contra hn
    obtain ⟨s,hs⟩ := (show 8∣t-3 by omega)
    have h3 : 3^(t-3) ≡ 1 [MOD 32] := by
      rw [hs,pow_mul]
      simpa only [one_pow] using (show 3^8 ≡ 1 [MOD 32] by decide).pow s
    have hY : 1+2^a*p^b ≡ 1 [MOD 32] := by
      apply Nat.ModEq.symm
      rw [Nat.modEq_iff_dvd' (Nat.le_add_right 1 _),Nat.add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ha5) _
    have hh := h3.mul (hY.pow 3)
    rw [he,one_pow,mul_one] at hh
    have hh' : 16*p^d+1 ≡ 17 [MOD 32] :=
      ((show p^d ≡ 1 [MOD 2] from Nat.odd_iff.mp (hpodd.pow)).mul_left' 16).add_right 1
    exact (by decide : ¬17 ≡ 1 [MOD 32]) (hh'.symm.trans hh)
  have hp4 : p%4=1 := by
    have := Nat.odd_iff.mp hpodd
    by_contra hn
    exact fourFactor84 hp (by omega) ha5 hao hb hb2 hbd hdo ht4 he
  have hp3 : p%3=2 := by
    have hd3 : 3∣2^4*p^d+1 := by
      rw [hy]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have hn : ¬3∣p := fun h3 => (hp.eq_one_or_self_of_dvd 3 h3).elim (by omega) (by omega)
    by_contra h
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,Nat.pow_mod p,
        show p%3=1 by omega,one_pow] at hd3
    contradiction
  have hper := shiftMod63 p q a b 4 d t 3 (by omega) hbd.le hx hy
  have hp8 := fourEuler84 hp hp3 hp4 ht4 (hper.of_dvd (dvd_pow_self _ hb.ne'))
  have hpr : p^d ≡ 5 [MOD 8] := (oddResidue84 hpodd hdo).trans hp8
  have hmain : 3^(t-3)*(1+2^a*p^b)^3 ≡ 81 [MOD 128] := by
    rw [he]
    exact (hpr.mul_left' 16).add_right 1
  refine ⟨hp8,?_⟩
  rcases residue128_84 hpodd hb2 ha5 hao with ⟨h,hY⟩|⟨h,hY⟩
  · left; refine ⟨h,?_⟩
    rcases shift128_84 ht4 with ⟨hu',hz⟩|⟨hu',hz⟩|⟨hu',hz⟩|⟨hu',hz⟩
    · exact False.elim ((by decide : ¬81 ≡ 81*33^3 [MOD 128]) (hmain.symm.trans (hz.mul (hY.pow 3))))
    · exact hu'
    · exact False.elim ((by decide : ¬81 ≡ 17*33^3 [MOD 128]) (hmain.symm.trans (hz.mul (hY.pow 3))))
    · exact False.elim ((by decide : ¬81 ≡ 49*33^3 [MOD 128]) (hmain.symm.trans (hz.mul (hY.pow 3))))
  · right; refine ⟨h,?_⟩
    rcases shift128_84 ht4 with ⟨hu',hz⟩|⟨hu',hz⟩|⟨hu',hz⟩|⟨hu',hz⟩
    · exact hu'
    · exact False.elim ((by decide : ¬81 ≡ 113*1^3 [MOD 128]) (hmain.symm.trans (hz.mul (hY.pow 3))))
    · exact False.elim ((by decide : ¬81 ≡ 17*1^3 [MOD 128]) (hmain.symm.trans (hz.mul (hY.pow 3))))
    · exact False.elim ((by decide : ¬81 ≡ 49*1^3 [MOD 128]) (hmain.symm.trans (hz.mul (hY.pow 3))))

end Stage84
#print axioms Stage84.fourEuler84
#print axioms Stage84.four84
