import All104

/-! A center and an endpoint both dividing their upper entries
exclude the short and cubic-to-quartic alternatives. -/
namespace Stage104
open Stage95 Stage96 Stage98 Stage99 Stage103
set_option maxHeartbeats 1500000

theorem crossCase104 {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i=0 ∨ i=2)
    (hd : x+i∣y+i) (hc : x+1∣y+1)
    (hu : y+1 < (x+1)^2 ∨ ((x+1)^3 ∣ y+1 ∧ y+1 ∣ (x+1)^4)) : False := by
  have hp : (x+i).Coprime (x+1) := by
    rcases hi with rfl|rfl
    · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (x+1))).symm
  have he : x+i ∣ y-x := by
    rw [show y-x=y+i-(x+i) by omega]
    exact Nat.dvd_sub hd (dvd_refl _)
  rcases hu with hsml|⟨hl,hh⟩
  · have hf : x+1 ∣ y-x := by simpa using Nat.dvd_sub hc (dvd_refl (x+1))
    have hg := Nat.le_of_dvd (show 0<y-x by omega) (hp.mul_dvd_of_dvd_of_dvd he hf)
    have h := (Nat.mul_le_mul_right (x+1) (show x≤x+i by omega)).trans hg
    nlinarith [Nat.sub_add_cancel hxy.le]
  obtain ⟨Z,hZ⟩ := hl
  have hz : 0<Z := Nat.pos_of_mul_pos_left (a:=(x+1)^3) (by rw [←hZ]; omega)
  have hz1 : 1<Z := by
    by_contra! h
    rw [show Z=1 by omega,mul_one] at hZ
    exact rankTwo98 hx hxy hs (by decide : 1≤2) (by decide : 0<3) (by decide : 0<1)
      (by rw [pow_one,←hZ])
  have hdv : Z∣x+1 := by
    rw [hZ,show (x+1)^4=(x+1)^3*(x+1) by ring] at hh
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hh
  have hz2 : Z<x+1 := by
    have := Nat.le_of_dvd (show 0<x+1 by omega) hdv
    by_contra! h
    rw [show Z=x+1 by omega,←pow_succ] at hZ
    exact rankTwo98 hx hxy hs (by decide : 1≤2) (by decide : 0<4) (by decide : 0<1)
      (by rw [pow_one,←hZ])
  have h1 : (x+1)^2 ≡ 1 [MOD x+i] := by
    rw [show (x+1)^2=x*(x+2)+1 by ring]
    have hv : x+i ∣ x*(x+2) := by
      rcases hi with rfl|rfl
      · exact dvd_mul_right _ _
      exact dvd_mul_left _ _
    simpa only [zero_add] using hv.modEq_zero_nat.add_right 1
  have h2 : (x+1)*Z ≡ x+1 [MOD x+i] := by
    have h0 := ((Nat.modEq_iff_dvd' hxy.le).mpr he).add_right 1
    rw [hZ,show (x+1)^3*Z=(x+1)^2*((x+1)*Z) by ring] at h0
    simpa only [one_mul] using ((h1.mul_right ((x+1)*Z)).symm.trans h0.symm)
  have h3 : x+i ∣ (x+1)*(Z-1) := by
    rw [Nat.mul_sub,mul_one]
    exact (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_right _ hz)).mp h2.symm
  have := Nat.le_of_dvd (show 0<Z-1 by omega) (hp.dvd_of_dvd_mul_left h3)
  omega

end Stage104
