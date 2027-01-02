import RowOrder115
import EvenOrder115

/-! A residue attaining the elementary size bound generates the
entire congruence kernel. The modulus need not be a prime power. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 1300000

def principalOrder115 {m : ℕ} (g : ℕ) (z : (ZMod m)ˣ) :=
  (z : ZMod m).val ≡ 1 [MOD g]

theorem saturatedOrder115 {m g : ℕ} [NeZero m] (hg : g∣m)
    (z : (ZMod m)ˣ) (hz : principalOrder115 g z)
    (ho : ∀ f : ℕ, z^f=1 ↔ m/g∣f) (w : (ZMod m)ˣ) :
    principalOrder115 g w ↔ ∃ e : ℕ, e<m/g ∧ z^e=w := by
  have hp : 0<g := Nat.pos_of_dvd_of_pos hg (Nat.pos_of_ne_zero (NeZero.ne _))
  have hs (u : (ZMod m)ˣ) : (u : ZMod m).val/g < m/g := by
    rw [Nat.div_lt_iff_lt_mul hp,Nat.div_mul_cancel hg]
    exact ZMod.val_lt _
  let index := fun u : (ZMod m)ˣ => (⟨_,hs u⟩ : Fin (m/g))
  have he {u v : (ZMod m)ˣ} (hu : principalOrder115 g u)
      (hv : principalOrder115 g v) (h : index u=index v) : u=v := by
    have hh : (u : ZMod m).val/g=(v : ZMod m).val/g := congrArg Fin.val h
    have hr : (u : ZMod m).val%g=(v : ZMod m).val%g := Nat.ModEq.trans hu (Nat.ModEq.symm hv)
    apply Units.ext
    apply ZMod.val_injective m
    exact (Nat.mod_add_div _ g).symm.trans (by rw [hh,hr,Nat.mod_add_div])
  have hz' (e : ℕ) : principalOrder115 g (z^e) := by
    have hh : (↑(z^e) : ZMod m).val ≡ (z : ZMod m).val^e [MOD m] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val,Units.val_pow_eq_pow_val]
    exact (hh.of_dvd hg).trans (by simpa only [one_pow] using (Nat.ModEq.pow e hz))
  have hlt {i j : Fin (m/g)} (h : z^i.val=z^j.val) : i.val≤j.val := by
    by_contra! hji
    have hd := (ho (i.val-j.val)).mp (by rw [pow_sub z hji.le,h,mul_inv_cancel])
    exact (not_le_of_gt i.isLt) ((Nat.le_of_dvd (Nat.sub_pos_of_lt hji) hd).trans
      (Nat.sub_le _ _))
  have hinj : Function.Injective (fun i : Fin (m/g) => index (z^i.val)) := by
    intro i j h
    have hh := he (hz' i.val) (hz' j.val) h
    exact Fin.ext (le_antisymm (hlt hh) (hlt hh.symm))
  constructor
  · intro hw
    obtain ⟨e,he'⟩ := Finite.surjective_of_injective hinj (index w)
    exact ⟨e.val,e.isLt,he (hz' _) hw he'⟩
  rintro ⟨e,_,rfl⟩
  exact hz' e

end Stage115
