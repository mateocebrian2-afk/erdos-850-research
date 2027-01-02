import Main115

/-! Simultaneous lifting of three quadratic values at an exterior prime. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

theorem reconstruct116 {S : Type*} [CommRing S] (u v w a b c : S)
    (hu : IsUnit (2*u)) (he : a+c=2*b+2*u)
    (hf : a^2+c^2+4*u*v=2*a*c+4*u*(b+u))
    (hd : 2*u*(w+1)+c=a) :
    a=u*((w+1)*(w+2))+v ∧ b=u*(w*(w+2))+v ∧ c=u*(w*(w+1))+v := by
  have ht := isUnit_of_mul_isUnit_left hu
  have hb : b=u*(w*(w+2))+v := by
    apply (ht.mul hu).mul_left_cancel
    linear_combination -hf - (2*u*(w+1)+a-c)*hd
  refine ⟨?_,hb,?_⟩
  · apply ht.mul_left_cancel
    linear_combination he - hd + 2*hb
  · apply ht.mul_left_cancel
    linear_combination he + hd + 2*hb

theorem adjust116 {u v A p d z : ℕ} {C : ℕ → ℕ} (_hA : 0<A) (hd : pool114 u v∣A)
    (hp : p.Prime) (hpA : ¬p∣A) (ho : Odd p) (hk : 0<d)
    (hz : ∀ i : ℕ, i≤2 → C i ≡ poly112 z u v i [MOD p])
    (he : C 0+C 2=2*C 1+2*u)
    (hf : C 0^2+C 2^2+4*u*v=2*C 0*C 2+4*u*(C 1+u)) :
    ∃ w : ℕ, z ≡ w [MOD v*(A*p)] ∧ ∀ i : ℕ, i≤2 → C i ≡ poly112 w u v i [MOD p^d] := by
  have hp0 : 0<p := hp.pos
  haveI : NeZero (p^d) := ⟨by positivity⟩
  have hpAc := hp.coprime_iff_not_dvd.mpr hpA
  have hpuv := hpAc.of_dvd_right hd
  unfold pool114 at hpuv
  simp only [Nat.coprime_mul_iff_right] at hpuv
  have hc := (hpuv.1.1.2.mul_right hpAc).symm
  have hp2 : p.Coprime 2 := Nat.coprime_two_right.mpr ho
  have htu := (hp2.mul_right hpuv.1.1.1).symm
  have hunit : IsUnit (2*(u:ZMod (p^d))) := by
    simpa using (ZMod.isUnit_iff_coprime _ _).mpr (htu.pow_right d)
  obtain ⟨a,ha⟩ := hunit
  let r := (↑(a⁻¹) : ZMod (p^d))*(C 0-C 2)-1
  obtain ⟨w,hw,hw'⟩ := Nat.chineseRemainder (hc.pow_right d) z r.val
  have hl : 2*(u:ZMod (p^d))*(↑w+1)+C 2=C 0 := by
    rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val] at hw'
    rw [hw',←ha]
    unfold r
    rw [sub_add_cancel,←mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul,sub_add_cancel]
  have hlin : 2*u*(w+1)+C 2 ≡ C 0 [MOD p] := by
    apply Nat.ModEq.of_dvd (dvd_pow_self p hk.ne')
    rw [←ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hl
  have hz0 := hz 0 (by decide)
  have hz2 := hz 2 (by decide)
  norm_num [poly112] at hz0 hz2
  have hzlin : 2*u*(z+1)+C 2 ≡ C 0 [MOD p] := by
    refine ((hz2.add_left _).trans ?_).trans hz0.symm
    rw [show 2*u*(z+1)+(u*(z*(z+1))+v)=u*((z+1)*(z+2))+v by ring]
  have hzw : z ≡ w [MOD p] :=
    Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_left_of_coprime htu.symm
      (Nat.ModEq.add_right_cancel' (C 2) (hzlin.trans hlin.symm)))
  refine ⟨w,?_,?_⟩
  · rw [←mul_assoc]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hw.symm,hzw⟩
  have ec := congrArg (fun t : ℕ => (t : ZMod (p^d))) he
  have fc := congrArg (fun t : ℕ => (t : ZMod (p^d))) hf
  push_cast at ec fc
  obtain ⟨h0,h1,h2⟩ := reconstruct116 (u:ZMod (p^d)) v w (C 0) (C 1) (C 2) ⟨a,ha⟩ ec fc hl
  intro i hi
  rw [←ZMod.natCast_eq_natCast_iff]
  interval_cases i <;> norm_num [poly112] <;> assumption

end Stage116
