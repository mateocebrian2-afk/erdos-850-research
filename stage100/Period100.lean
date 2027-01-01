import Lift100
import Bounds100

/-! Exact periods at the bases and their common powers. -/
namespace Stage100
open Stage99
set_option maxHeartbeats 1500000

theorem periodLeft100 {A B a b c d u v r : ℕ}
    (hB : 1<B) (h4 : B%4=1) (ha : 0<a) (hc : 0<c) (hd : 0<d)
    (hcd : Nat.Coprime c d)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) (hr : 0<r)
    (ht : A ∣ 2^(v*r)-1) : d ∣ r := by
  have hh : 2^v*B^c ≡ 1 [MOD A] := by
    rw [←he]
    exact ((Nat.modEq_iff_dvd' (show 1≤A^a+1 by omega)).mpr
      (by rw [Nat.add_sub_cancel]; exact dvd_pow_self A ha.ne')).symm
  have hp := hh.pow r
  rw [mul_pow,←pow_mul,←pow_mul,one_pow] at hp
  have ht' := (Nat.modEq_iff_dvd' (show 1≤2^(v*r) from Nat.pow_pos (by decide))).mpr ht
  have ht'' := (ht'.mul_right (B^(c*r))).trans hp
  rw [one_mul] at ht''
  exact hcd.symm.dvd_of_dvd_mul_left (minusPeriod100 hB h4 hd hf (by positivity : 0<c*r)
    ((Nat.modEq_iff_dvd' (Nat.pow_pos (by omega : 0<B))).mp ht''.symm))

theorem periodRight100 {A B a b c d u v r : ℕ}
    (hA : 1<A) (ho : Odd A) (ha : Odd a) (hb : 0<b) (hd : 0<d)
    (hab : Nat.Coprime a b)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) (hr : 0<r)
    (ht : B ∣ 2^(u*r)-1) : a ∣ r := by
  have hh : (2:ℤ)^u*A^b ≡ -1 [ZMOD (B:ℤ)] := by
    have hm := Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr
      (show B∣2^u*A^b+1 by rw [←hf]; exact dvd_pow_self B hd.ne'))
    push_cast at hm
    apply Int.ModEq.add_right_cancel' 1
    rwa [neg_add_cancel]
  have hp := hh.pow (r*2)
  rw [mul_pow,←pow_mul,←pow_mul,←mul_assoc,←mul_assoc,
      pow_mul _ (u*r),Even.neg_one_pow
        (show Even (r*2) from even_iff_two_dvd.mpr (dvd_mul_left _ _))] at hp
  have ht' := (Nat.modEq_iff_dvd' (show 1≤2^(u*r) from Nat.pow_pos (by decide))).mpr ht
  have ht'' := (Int.natCast_modEq_iff.mpr ht').pow 2
  push_cast at ht''
  have hu := (ht''.mul_right ((A:ℤ)^(b*r*2))).trans hp
  rw [one_mul] at hu
  have hz : A^(b*r*2) ≡ 1 [MOD B] := Int.natCast_modEq_iff.mp (by push_cast; exact hu)
  have hdiv := plusPeriod100 hA ho ha he (by positivity : 0<b*r*2)
    (even_iff_two_dvd.mpr (dvd_mul_left 2 (b*r)))
    ((Nat.modEq_iff_dvd' (Nat.pow_pos (by omega : 0<A))).mp hz.symm)
  rw [mul_comm (b*r)] at hdiv
  exact hab.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp hdiv)

theorem exactPeriods100 {A B a b c d u v : ℕ}
    (hA : 1<A) (hB : 1<B) (oA : Odd A) (h4 : B%4=1)
    (oa : Odd a) (ob : Odd b) (hc : 0<c) (hd : 0<d)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) :
    ∀ r : ℕ, 0<r →
      (A ∣ 2^(v*r)-1 ↔ d ∣ r) ∧ (B ∣ 2^(u*r)-1 ↔ a ∣ r) ∧
      (A^(min a b) ∣ 2^(v*r)-1 ↔ d ∣ r) ∧ (B^(min c d) ∣ 2^(u*r)-1 ↔ a ∣ r) := by
  intro r hr
  obtain ⟨hl,hh,_⟩ := flipOrder99 oA (Nat.odd_iff.mpr (by omega : B%2=1)) oa ob he hf
  have ha := oa.pos
  have hb := ob.pos
  have hm := dvd_pow_self A (by omega : min a b≠0)
  have hn := dvd_pow_self B (by omega : min c d≠0)
  have hl' (h : d∣r) := hl.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (mul_dvd_mul_left v h))
  have hh' (h : a∣r) := hh.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (mul_dvd_mul_left u h))
  have pl := periodLeft100 hB h4 ha hc hd hcd he hf hr
  have pr := periodRight100 hA oA oa hb hd hab he hf hr
  exact ⟨⟨pl, fun h => hm.trans (hl' h)⟩, ⟨pr, fun h => hn.trans (hh' h)⟩,
    ⟨fun h => pl (hm.trans h),hl'⟩, ⟨fun h => pr (hn.trans h),hh'⟩⟩

end Stage100
