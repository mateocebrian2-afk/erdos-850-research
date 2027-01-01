import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace Stage83
set_option maxHeartbeats 1500000

/-- The factor containing the full p-power is K+1. Removing that
    power and the exact dyadic factors gives two reciprocal residues. -/
theorem factor83 {p a b d K Y : ℕ}
    (hp : p.Prime) (hp4 : p%4=3) (ha : 5≤a) (hb : 0<b) (hb2 : Even b)
    (hd : b<d) (hY : Y=1+2^a*p^b) (hK : K%16=11)
    (hplus : p^b ∣ K+1) (he : Y*K^2=8*p^d+1) :
    ∃ A D : ℕ, K+1=4*p^b*A ∧ K=2*D+1 ∧ A%4=3 ∧
      Y*A*D+2^(a-3)=p^(d-b) ∧
      p^(d-b) ≡ 2^(a-3) [MOD A] ∧ A ≡ 2^(a-3) [MOD p] := by
  have hp2 := (Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega))).symm
  have hc : Nat.Coprime 4 (p^b) := hp2.pow 2 b
  obtain ⟨A,hA⟩ := hc.mul_dvd_of_dvd_of_dvd (show 4∣K+1 by omega) hplus
  let D := K/2
  have hD : K=2*D+1 := by unfold D; omega
  have hp4b : p^b ≡ 1 [MOD 4] := by
    obtain ⟨s,hs⟩ := hb2
    have H : p^2 ≡ 1 [MOD 4] := by
      unfold Nat.ModEq
      rw [Nat.pow_mod,hp4]
    rw [hs,←two_mul,pow_mul]
    simpa only [one_pow] using H.pow s
  have hA4 : A%4=3 := by
    have h3 : p^b*A ≡ 3 [MOD 4] := by
      rw [mul_assoc] at hA
      unfold Nat.ModEq
      omega
    exact (show A ≡ 3 [MOD 4] from
      (show A ≡ p^b*A [MOD 4] by simpa using hp4b.symm.mul_right A).trans h3)
  have hfac : (4*p^b*A)*(2*D)+1=K^2 := by rw [←hA,hD]; ring
  have hscale : 1+8*p^b*2^(a-3)=Y := by
    rw [hY,show 8*p^b*2^(a-3)=2^3*2^(a-3)*p^b by ring,←pow_add,Nat.add_sub_of_le (by omega)]
  have hid : Y*A*D+2^(a-3)=p^(d-b) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<8*p^b from Nat.mul_pos (by decide) (pow_pos hp.pos _))
    apply Nat.add_right_cancel (m:=1)
    calc
      8*p^b*(Y*A*D+2^(a-3))+1 =
          Y*((4*p^b*A)*(2*D))+(1+8*p^b*2^(a-3)) := by ring
      _ = Y*K^2 := by rw [hscale,←hfac]; ring
      _ = 8*p^b*p^(d-b)+1 := by rw [he,mul_assoc,←pow_add,Nat.add_sub_of_le hd.le]
  refine ⟨A,D,hA,hD,hA4,hid,?_,?_⟩
  · rw [←hid]
    have hzero : Y*A*D ≡ 0 [MOD A] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    simpa using hzero.add_right (2^(a-3))
  · letI : Fact p.Prime := ⟨hp⟩
    have hb0 : (p:ZMod p)^b=0 := by rw [ZMod.natCast_self,zero_pow hb.ne']
    have hy : (Y:ZMod p)=1 := by rw [hY]; push_cast; rw [hb0,mul_zero,add_zero]
    have hk := congrArg (fun z : ℕ => (z:ZMod p)) hA
    rw [hD] at hk
    push_cast at hk
    rw [hb0,mul_zero,zero_mul] at hk
    have h2 : (2:ZMod p)≠0 := by
      exact_mod_cast (show (↑(2:ℕ):ZMod p) ≠ 0 by
        rw [Ne,ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have hd' : (D:ZMod p) = -1 := by
      apply mul_left_cancel₀ h2
      linear_combination hk
    have H := congrArg (fun z : ℕ => (z:ZMod p)) hid
    push_cast at H
    rw [hy,hd',ZMod.natCast_self, zero_pow (show d-b≠0 by omega)] at H
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    push_cast
    linear_combination -H

end Stage83
#print axioms Stage83.factor83
