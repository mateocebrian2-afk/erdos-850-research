import SaturatedOrder115

/-! Representatives of reduced ratios and their exact cyclic images. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 1300000

def unitOrder115 {m : ℕ} (z : (ZMod m)ˣ) (A B : ℕ) :=
  (z : ZMod m)*B=A

theorem ratioOrder115 {m A B : ℕ} (ha : A.Coprime m) (hb : B.Coprime m) :
    ∃ z : (ZMod m)ˣ, unitOrder115 z A B := by
  let a := ZMod.unitOfCoprime A ha
  let b := ZMod.unitOfCoprime B hb
  refine ⟨a/b,?_⟩
  unfold unitOrder115
  rw [← ZMod.coe_unitOfCoprime B hb,← ZMod.coe_unitOfCoprime A ha]
  exact (Units.val_mul _ b).symm.trans (congrArg Units.val (div_mul_cancel a b))

theorem unitsOrder115 {m A B : ℕ} [NeZero m]
    (hBA : B<A) (hb : B.Coprime m) {z : (ZMod m)ˣ} (hz : unitOrder115 z A B) :
    principalOrder115 (m.gcd (A-B)) z ∧
    ∀ f : ℕ, z^f=1 ↔ A^f ≡ B^f [MOD m] := by
  have hw (f : ℕ) : (↑(z^f) : ZMod m).val*B^f ≡ A^f [MOD m] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      ZMod.natCast_zmod_val,Units.val_pow_eq_pow_val,←mul_pow]
    exact congrArg (fun v => v^f) hz
  constructor
  · have hh : (z : ZMod m).val*B ≡ A [MOD m] := by simpa only [pow_one] using hw 1
    have hg : A ≡ B [MOD m.gcd (A-B)] :=
      ((Nat.modEq_iff_dvd' hBA.le).mpr (Nat.gcd_dvd_right _ _)).symm
    apply Nat.ModEq.cancel_right_of_coprime (hb.of_dvd_right (Nat.gcd_dvd_left m (A-B))).symm
    rw [one_mul]
    exact (hh.of_dvd (Nat.gcd_dvd_left _ _)).trans hg
  intro f
  constructor
  · intro h
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,←show
      (z : ZMod m)*B=A from hz,mul_pow,←Units.val_pow_eq_pow_val,h,Units.val_one,one_mul]
  intro h
  have hc : (↑(z^f) : ZMod m).val ≡ 1 [MOD m] := by
    apply Nat.ModEq.cancel_right_of_coprime (hb.pow_left f).symm
    rw [one_mul]
    exact (hw f).trans h
  rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,Nat.cast_one] at hc
  exact Units.ext hc

theorem principalImageOrder115 {m A B : ℕ} [NeZero m]
    (hBA : B<A) (hb : B.Coprime m) {z : (ZMod m)ˣ} (hz : unitOrder115 z A B)
    (ht : ∀ f : ℕ, A^f ≡ B^f [MOD m] ↔ m∣f*(A-B)) :
    ∀ w : (ZMod m)ˣ, principalOrder115 (m.gcd (A-B)) w ↔
      ∃ e : ℕ, e<m/m.gcd (A-B) ∧ z^e=w := by
  obtain ⟨hp,ho⟩ := unitsOrder115 hBA hb hz
  exact saturatedOrder115 (Nat.gcd_dvd_left _ _) z hp
    (fun f => (ho f).trans ((ht f).trans (periodOrder115 (Nat.pos_of_ne_zero (NeZero.ne _)) f)))

end Stage115
