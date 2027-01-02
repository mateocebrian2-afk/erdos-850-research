import ImageProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

def curveProfile118 (u v M : ℕ) (a : Fin 3 → ℕ) :=
  a 0+a 2 ≡ 2*a 1+2*u [MOD M] ∧
  a 0^2+a 2^2+4*u*v ≡ 2*a 0*a 2+4*u*(a 1+u) [MOD M]

theorem forwardProfile118 {u v M z : ℕ} {a : Fin 3 → ℕ}
    (h : ∀ i : Fin 3, a i ≡ poly112 z u v i.val [MOD M]) :
    curveProfile118 u v M a := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [←ZMod.natCast_eq_natCast_iff] at h0 h1 h2
  unfold curveProfile118
  constructor <;> rw [←ZMod.natCast_eq_natCast_iff] <;> push_cast <;>
    rw [h0,h1,h2] <;> norm_num [poly112] <;> ring

private theorem multiplied {R : Type*} [CommRing R] (u v w a b c : R)
    (he : a+c=2*b+2*u) (hf : a^2+c^2+4*u*v=2*a*c+4*u*(b+u))
    (hd : 2*u*(w+1)+c=a) :
    4*u*a=4*u*(u*((w+1)*(w+2))+v) ∧
    4*u*b=4*u*(u*(w*(w+2))+v) ∧
    4*u*c=4*u*(u*(w*(w+1))+v) := by
  have hb : 4*u*b=4*u*(u*(w*(w+2))+v) := by
    linear_combination -hf - (2*u*(w+1)+a-c)*hd
  refine ⟨?_,hb,?_⟩
  · linear_combination 2*u*he - 2*u*hd + hb
  · linear_combination 2*u*he + 2*u*hd + hb

/-- The factor 4u in the modulus makes the two equations sufficient
even at every prime dividing 2u, once the linear equation is solved. -/
theorem inverseProfile118 {u v M z : ℕ} {a : Fin 3 → ℕ} (hu : 0<u)
    (h : curveProfile118 u v (4*u*M) a) (hd : 2*u*(z+1)+a 2 ≡ a 0 [MOD 4*u*M])
    (i : Fin 3) : a i ≡ poly112 z u v i.val [MOD M] := by
  obtain ⟨he,hf⟩ := h
  rw [←ZMod.natCast_eq_natCast_iff] at he hf hd
  push_cast at he hf hd
  obtain ⟨h0,h1,h2⟩ := multiplied (u : ZMod (4*u*M)) v z (a 0) (a 1) (a 2) he hf hd
  apply Nat.ModEq.mul_left_cancel' (Nat.mul_pos (by decide : 0<4) hu).ne'
  rw [←ZMod.natCast_eq_natCast_iff]
  fin_cases i <;> norm_num [poly112] <;> assumption

end Stage118
