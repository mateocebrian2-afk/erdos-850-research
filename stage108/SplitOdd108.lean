import OrderOdd108

/-! Odd common bases force a square K supported on primes with 2 a square. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 1500000

theorem splitOdd108 {q a b K X : ℕ} (_hq : 1<q) (_ha : 0<a) (hab : a<b)
    (hK : K=q^a) (ho : ¬2∣K) (he : 2*q^b+K=(K+2)*X^2) :
    (∃ w Z : ℕ, K=w^2 ∧ X=w*Z ∧ w.Coprime Z ∧
      2*q^(b-a)+1=(K+2)*Z^2) ∧
    ∀ p : ℕ, p.Prime → p∣K → p%8=1 ∨ p%8=7 := by
  have hk : 0<K := by omega
  have he' : K*(2*q^(b-a)+1)=(K+2)*X^2 := by
    rw [←he,hK,mul_add,mul_one,mul_left_comm,←pow_add,Nat.add_sub_of_le hab.le]
  have hc : K.Coprime (K+2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
  have hd : K+2∣2*q^(b-a)+1 := hc.symm.dvd_of_dvd_mul_left
    (by rw [he'];exact dvd_mul_right _ _)
  obtain ⟨U,hu⟩ := hd
  have hu0 : 0<U := Nat.pos_of_mul_pos_left (a:=K+2) (by omega)
  have heq : K*U=X^2 := by
    apply Nat.mul_left_cancel (show 0<K+2 by omega)
    rw [mul_left_comm,←hu,he']
  have hu' : K.Coprime U := by
    apply Nat.coprime_of_dvd
    intro p hp hpk hpu
    have hpq := hp.dvd_of_dvd_pow (by rwa [←hK] : p∣q^a)
    apply hp.not_dvd_one
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hpq (by omega : b-a≠0)) 2)).mp
    rw [hu]
    exact dvd_mul_of_dvd_right hpu _
  obtain ⟨w,Z,hw,hZ,hc'⟩ := splitSquares96 hk hu0 (show IsSquare (K*U) from ⟨X,by rwa [←pow_two]⟩)
  rw [hu'.gcd_eq_one,one_mul] at hw hZ
  rw [hZ] at hu
  refine ⟨⟨w,Z,hw,?_,hc',hu⟩,?_⟩
  · apply (Nat.pow_left_inj (by decide : 2≠0)).mp
    rw [mul_pow,←hw,←hZ,heq]
  intro p hp hpk
  letI : Fact p.Prime := ⟨hp⟩
  have hpq := hp.dvd_of_dvd_pow (by rwa [←hK] : p∣q^a)
  have hh : (1:ZMod p)=2*(Z:ZMod p)^2 := by
    have ht := congrArg (fun t : ℕ => (t:ZMod p)) hu
    have hk' := (ZMod.natCast_eq_zero_iff K p).mpr hpk
    have hq' := (ZMod.natCast_eq_zero_iff q p).mpr hpq
    simpa [hk',hq',zero_pow (show b-a≠0 by omega)] using ht
  have hsq : IsSquare (2:ZMod p) := by
    refine ⟨2*(Z:ZMod p),?_⟩
    calc
      (2:ZMod p) = 2*1 := by ring
      _ = _ := by rw [hh];ring
  have := (ZMod.exists_sq_eq_two_iff (p:=p) (by rintro rfl;exact ho hpk)).mp hsq
  omega

end Stage108
