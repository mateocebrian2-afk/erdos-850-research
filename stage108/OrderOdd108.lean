import OddCenter107

/-! A short nonzero residue forces the central power to exceed
successive powers of the odd step. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 1600000

theorem residueOdd108 {q a b k d : ℕ} (_hq : 1<q) (ho : ¬2∣q)
    (hk : 0<k) (he : a*k=b+d) (hb : q^b ≡ 1 [MOD q^a+2]) :
    q^a+2 ≤ q^d+2^k := by
  let T := q^a+2
  have ha : (↑(q^a:ℕ):ℤ) ≡ -2 [ZMOD (T:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1, by unfold T;push_cast;ring⟩
  have h := ha.pow k
  rw [←Nat.cast_pow,←pow_mul,he,pow_add,Nat.cast_mul] at h
  have hb' : (↑(q^b:ℕ):ℤ) ≡ 1 [ZMOD (T:ℤ)] := by
    simpa [T] using Int.natCast_modEq_iff.mpr hb
  have hm := (hb'.mul_right (↑(q^d:ℕ):ℤ)).symm.trans h
  rw [one_mul] at hm
  by_contra! hlt
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp hm)
    ((Int.natAbs_sub_le _ _).trans_lt (by
      rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast]
      change 2^k+q^d<q^a+2
      omega))
  have hh := congrArg Int.natAbs (sub_eq_zero.mp hz)
  rw [Int.natAbs_pow,Int.natAbs_natCast] at hh
  have h2 : 2∣q^d := by rw [←hh];exact dvd_pow_self 2 hk.ne'
  exact ho (Nat.prime_two.dvd_of_dvd_pow h2)

theorem powerOdd108 {q a b n : ℕ} (hq : 1<q) (ho : ¬2∣q)
    (_ha : 0<a) (hb : 0<b) (hm : q^b ≡ 1 [MOD q^a+2])
    (hn : 2^(n+1)≤q^a) : (q^a)^n<q^b := by
  rw [←pow_mul]
  apply Nat.pow_lt_pow_right hq
  by_contra! hle
  have hh : ∃ k : ℕ, b≤a*k := ⟨n,hle⟩
  let k := Nat.find hh
  have hk : 0<k := by
    by_contra! hk
    have := Nat.find_spec hh
    rw [show Nat.find hh=0 by omega,mul_zero] at this
    omega
  have hkn : k≤n := Nat.find_min' hh hle
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show b≤a*k from Nat.find_spec hh)
  have hd' : d<a := by
    have h := Nat.find_min hh (show k-1<k by omega)
    rw [Nat.mul_sub,mul_one] at h
    omega
  have ht := residueOdd108 hq ho hk hd hm
  have hp := Nat.pow_le_pow_right (by omega : 0<q) (show d+1≤a by omega)
  rw [pow_succ] at hp
  have hv := Nat.mul_le_mul_left (q^d) (show 2≤q by omega)
  have hk' := Nat.pow_le_pow_right (by decide : 0<2) hkn
  rw [pow_succ] at hn
  omega

theorem centralPowerOdd108 {X B K n q a b : ℕ} (hK : K=q^a) (hB : B=q^b)
    (hq : 1<q) (hodd : ¬2∣K) (ha : 0<a) (hb : 0<b)
    (he : 2*B+K=(K+2)*X^2) (hn : 2^(n+1)≤K) :
    K^n<B := by
  have ho : ¬2∣q := fun hd => hodd (by rw [hK];exact dvd_pow hd ha.ne')
  have hm : 2*B+K ≡ 2*1+K [MOD K+2] := by
    rw [he,show 2*1+K=K+2 by omega]
    exact (dvd_mul_right (K+2) (X^2)).modEq_zero_nat.trans (dvd_refl (K+2)).modEq_zero_nat.symm
  have hc : (K+2).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have he' : B ≡ 1 [MOD K+2] :=
    Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one (Nat.ModEq.add_right_cancel' K hm)
  rw [hB,hK] at he' ⊢
  exact powerOdd108 hq ho ha hb he' (by rwa [←hK])

end Stage108
