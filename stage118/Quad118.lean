import Main117

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def curve118 (u v C : ℕ) (a : ℕ → ℕ) :=
  a 0+a 2 ≡ 2*a 1+2*u [MOD C] ∧
  a 0^2+a 2^2+4*u*v ≡ 2*a 0*a 2+4*u*(a 1+u) [MOD C]

theorem curvePoint118 {u v C : ℕ} (hC : 0<C) (hcu : (2*u).Coprime C) (a : ℕ → ℕ) :
    curve118 u v C a ↔ ∃ x : ℕ, ∀ i : ℕ, i≤2 → a i ≡ poly112 x u v i [MOD C] := by
  letI : NeZero C := ⟨hC.ne'⟩
  have ht : IsUnit (2*(u:ZMod C)) := by
    simpa using (ZMod.isUnit_iff_coprime _ _).mpr hcu
  constructor
  · rintro ⟨he,hf⟩
    obtain ⟨b,hb⟩ := ht
    let r := (↑(b⁻¹) : ZMod C)*(a 0-a 2)-1
    have hl : 2*(u:ZMod C)*(↑r.val+1)+a 2=a 0 := by
      rw [ZMod.natCast_zmod_val]
      unfold r
      rw [sub_add_cancel,←hb,←mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul,sub_add_cancel]
    rw [←ZMod.natCast_eq_natCast_iff] at he hf
    push_cast at he hf
    obtain ⟨h0,h1,h2⟩ := reconstruct116 (u:ZMod C) v r.val (a 0) (a 1) (a 2) ⟨b,hb⟩ he hf hl
    rw [ZMod.natCast_zmod_val] at h0 h1 h2
    refine ⟨r.val,?_⟩
    intro i hi
    rw [←ZMod.natCast_eq_natCast_iff]
    interval_cases i <;> norm_num [poly112] <;> assumption
  rintro ⟨x,hx⟩
  have h0 := hx 0 (by decide)
  have h1 := hx 1 (by decide)
  have h2 := hx 2 (by decide)
  rw [←ZMod.natCast_eq_natCast_iff] at h0 h1 h2
  unfold curve118
  constructor <;> rw [←ZMod.natCast_eq_natCast_iff] <;> push_cast <;>
    rw [h0,h1,h2] <;> norm_num [poly112] <;> ring

end Stage118
