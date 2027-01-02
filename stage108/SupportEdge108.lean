import IdentityEdge108

/-! Exact divisor tests for both endpoints together and for the center. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 1800000

theorem divisorEdge108 {G U V Z : ℕ}
    (hz : Z+3*V+2*G^2*U*V^2=4*U+G*V*(2*U+V)+G^2*V*U^2+G^3*U^2*V^2)
    {d : ℕ} (hd : d∣G) : d∣Z ↔ 4*U ≡ 3*V [MOD d] := by
  have he : Z+3*V ≡ 4*U [MOD d] := by
    have hu : d∣2*G^2*U*V^2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _) _) _
    have hv : d∣G*V*(2*U+V)+G^2*V*U^2+G^3*U^2*V^2 := by
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hd (by decide)) _) _))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hd (by decide)) _) _)
    rw [add_assoc (4*U+_),add_assoc (4*U),←add_assoc (G*V*_)] at hz
    exact Nat.ModEq.add_right_cancel (hu.modEq_zero_nat.trans hv.zero_modEq_nat) (hz ▸ Nat.ModEq.refl _)
  constructor
  · intro h
    simpa using he.symm.trans (h.modEq_zero_nat.add_right (3*V))
  intro h
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_right_cancel' (3*V)
  simpa using he.trans h

theorem divisorCenterEdge108 {x G U V B : ℕ}
    (hH : x*(x+2)=G*V) (hb : 2*V*B+(2*U+V)*(x+1)^2=U+3*V+U*(x+1)^4)
    {d : ℕ} (hd : d∣(x+1)^2) : d∣2*B ↔ d∣U+3*V := by
  have hcop : d.Coprime V := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpv
    have hh := hpv.trans (dvd_mul_left V G)
    have h1 := (Nat.dvd_add_right hh).mp
      (show p∣G*V+1 by rw [show G*V+1=(x+1)^2 by linarith only [hH]];exact hpd.trans hd)
    exact hp.not_dvd_one h1
  have hv := dvd_mul_of_dvd_right hd (2*U+V)
  have hw := dvd_mul_of_dvd_right (hd.trans (pow_dvd_pow (x+1) (by decide : 2≤4))) U
  have h : d∣2*V*B ↔ d∣U+3*V := by rw [←Nat.dvd_add_left hv,hb,Nat.dvd_add_left hw]
  rw [←h,mul_comm 2 V,mul_assoc]
  exact ⟨fun h => dvd_mul_of_dvd_right h _,hcop.dvd_of_dvd_mul_left⟩

theorem excessEdge108 {M G Z p : ℕ} (hM : 0<M) (hp : p.Prime)
    (hz : 4*M=G*Z) (h : p∣M/G.gcd M) : p∣Z := by
  let L := G.gcd M
  have hl : 0<L := Nat.gcd_pos_of_pos_right _ hM
  have he : 4*(M/L)=(G/L)*Z := by
    apply Nat.mul_left_cancel hl
    rw [mul_left_comm,Nat.mul_div_cancel' (show L∣M from Nat.gcd_dvd_right _ _),
      ←mul_assoc,Nat.mul_div_cancel' (show L∣G from Nat.gcd_dvd_left _ _),hz]
  have hc : (G/L).Coprime (M/L) := Nat.coprime_div_gcd_div_gcd hl
  have hd : p∣(G/L)*Z := by rw [←he];exact dvd_mul_of_dvd_right h _
  rcases hp.dvd_mul.mp hd with h'|h'
  · have hh := Nat.dvd_gcd h' h
    rw [hc.gcd_eq_one] at hh
    exact (hp.not_dvd_one hh).elim
  exact h'

end Stage108
