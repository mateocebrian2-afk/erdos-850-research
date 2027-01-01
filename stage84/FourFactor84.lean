import FourJacobi84
import Mathlib.Tactic.Ring

namespace Stage84
set_option maxHeartbeats 1500000

theorem oddResidue84 {p d : ℕ} (hp : Odd p) (hd : Odd d) :
    p^d ≡ p [MOD 8] := by
  have hp2 := Nat.odd_iff.mp hp
  have hs : p^2 ≡ 1 [MOD 8] := by
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with h|h|h|h <;> rw [h]
  obtain ⟨i,hi⟩ := hd
  rw [hi,pow_succ,pow_mul]
  simpa using (hs.pow i).mul_right p

/-- At p = 3 modulo 4 the half-period is a square modulo p. This
    places the entire p-power in K−1 rather than K+1. -/
private theorem fourMinus84 {p a b d T K Y : ℕ}
    (hp : p.Prime) (hp4 : p%4=3) (hb : 0<b) (hd : b<d) (ht : T%8=4)
    (hY : Y=1+2^a*p^b) (hK : K=3^(T/2)*Y) (he : Y*K^2=16*p^d+1) :
    p^b ∣ K-1 := by
  have hy : 1 ≡ Y [MOD p^b] := by
    rw [hY,Nat.modEq_iff_dvd' (Nat.le_add_right 1 _),Nat.add_sub_cancel_left]
    exact dvd_mul_left _ _
  have hr : 1 ≡ 16*p^d+1 [MOD p^b] := by
    rw [Nat.modEq_iff_dvd' (by omega : 1 ≤ 16*p^d+1),Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ hd.le) _
  have hk2 : K^2 ≡ 1 [MOD p^b] := by
    have H := hy.mul_right (K^2)
    rw [one_mul,he] at H
    exact H.trans hr.symm
  have hn : ¬ p ∣ K+1 := by
    intro hh
    letI : Fact p.Prime := ⟨hp⟩
    have hy1 : (Y:ZMod p)=1 := by
      rw [hY]
      push_cast
      rw [ZMod.natCast_self,zero_pow hb.ne',mul_zero,add_zero]
    rw [← ZMod.natCast_eq_zero_iff, hK,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
        Nat.cast_ofNat,Nat.cast_one,hy1,mul_one,←neg_eq_iff_add_eq_zero] at hh
    apply ZMod.exists_sq_eq_neg_one_iff.mp _ hp4
    refine ⟨(3:ZMod p)^(T/4),?_⟩
    rw [← pow_two,← pow_mul,show T/4*2=T/2 by omega]
    rw [←hh,neg_neg]
  have hcancel : (K+1)*K ≡ (K+1)*1 [MOD p^b] := by
    rw [add_mul,one_mul,mul_one,←pow_two,add_comm K 1]
    exact hk2.add_right K
  have hk : K ≡ 1 [MOD p^b] :=
    hcancel.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr hn).pow_left b)
  have hkpos : 1≤K := by
    rw [hK,hY]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  exact (Nat.modEq_iff_dvd' hkpos).mp hk.symm

/-- For c=4, p cannot be 3 modulo 4. -/
theorem fourFactor84 {p a b d T : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (ha : 5≤a) (hao : Odd a) (hb : 0<b) (hb2 : Even b) (hd : b<d)
    (hdo : Odd d) (ht : T%8=4) (he : 3^T*(1+2^a*p^b)^3=16*p^d+1) : False := by
  let Y := 1+2^a*p^b
  let K := 3^(T/2)*Y
  have hmain : Y*K^2=16*p^d+1 := by
    rw [←he]
    change Y*(3^(T/2)*Y)^2=3^T*Y^3
    rw [mul_pow,←pow_mul,show T/2*2=T by omega]
    ring
  have hminus := fourMinus84 hp hp4 hb hd ht (show Y=1+2^a*p^b from rfl) rfl hmain
  have hy : Y ≡ 1 [MOD 16] := by
    apply Nat.ModEq.symm
    rw [show Y=1+2^a*p^b from rfl,Nat.modEq_iff_dvd' (Nat.le_add_right 1 _),Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 4≤a by omega)) _
  have hk : K%16=9 := by
    have h3 := (show 3^2 ≡ 9 [MOD 16] by decide).mul
      ((show 3^4 ≡ 1 [MOD 16] by decide).pow (T/8))
    rw [one_pow,mul_one,←pow_mul,←pow_add,show 2+4*(T/8)=T/2 by omega] at h3
    exact (show K ≡ 9 [MOD 16] by simpa [K] using h3.mul hy)
  have hpo := hp.odd_of_ne_two (by omega)
  have hc : Nat.Coprime 8 (p^b) := (Nat.coprime_two_left.mpr hpo).pow 3 b
  obtain ⟨A,hA⟩ := hc.mul_dvd_of_dvd_of_dvd (show 8∣K-1 by omega) hminus
  have hka : K=8*p^b*A+1 := by omega
  let D := 4*p^b*A+1
  have hkd : K+1=2*D := by unfold D; rw [hka]; ring
  have hD5 : D ≡ 5 [MOD 8] := by unfold Nat.ModEq; omega
  have hfac : (16*p^b)*A*D+1=K^2 := by rw [hka]; unfold D; ring
  have hscale : 1+16*p^b*2^(a-4)=Y := by
    unfold Y
    rw [show 16*p^b*2^(a-4)=2^4*2^(a-4)*p^b by ring,←pow_add,Nat.add_sub_of_le (by omega)]
  have hid : Y*A*D+2^(a-4)=p^(d-b) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<16*p^b from Nat.mul_pos (by decide) (pow_pos hp.pos _))
    apply Nat.add_right_cancel (m:=1)
    calc
      16*p^b*(Y*A*D+2^(a-4))+1 =
          Y*((16*p^b)*A*D)+(1+16*p^b*2^(a-4)) := by ring
      _ = Y*K^2 := by rw [hscale,←hfac]; ring
      _ = 16*p^b*p^(d-b)+1 := by rw [hmain,mul_assoc,←pow_add,Nat.add_sub_of_le hd.le]
  have hdo' := Nat.odd_iff.mp hdo
  have hao' := Nat.odd_iff.mp hao
  have hb' := Nat.even_iff.mp hb2
  have hm : Odd (d-b) := Nat.odd_iff.mpr (by omega)
  apply fourJacobi84 (A:=A) (n:=a-4) hp4 hm (Nat.odd_iff.mpr (by omega))
  · have hh := ((((hy.of_dvd (by decide : 8∣16)).mul_right A).mul hD5).add_right (2^(a-4)))
    rw [hid,one_mul] at hh
    exact hh.symm.trans (oddResidue84 hpo hm)
  · rw [←hid]
    have hzero : Y*A*D ≡ 0 [MOD A] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    simpa using hzero.add_right (2^(a-4))
  · have H := congrArg (fun z : ℕ => (z:ZMod p)) hid
    unfold Y D at H
    push_cast at H
    rw [ZMod.natCast_self,zero_pow hb.ne',zero_pow (show d-b≠0 by omega),
        mul_zero,mul_zero,zero_mul,zero_add,add_zero,one_mul,mul_one] at H
    exact eq_neg_of_add_eq_zero_left H

end Stage84
#print axioms Stage84.oddResidue84
#print axioms Stage84.fourFactor84
