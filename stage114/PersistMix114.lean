import LiftMix114

/-! The center representative passes the reverse quadratic at every
prime of E to any common depth, and the full condition modulo u.
The endpoint failure in concreteMix114 still prevents a match. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113

set_option maxHeartbeats 800000

private theorem powerMix114 : fullMix114 (330164^21360) 660331 := by
  have h1 : 330164^16 ≡ 119091297481 [MOD 660331^2] := by decide
  have h2 := (h1.pow 5).trans (show 119091297481^5 ≡ 381531432923 [MOD 660331^2] by decide)
  have h3 := (h2.pow 3).trans (show 381531432923^3 ≡ 229261673754 [MOD 660331^2] by decide)
  have h4 := (h3.pow 89).trans (show 229261673754^89 ≡ 132411553114 [MOD 660331^2] by decide)
  rw [←pow_mul,←pow_mul,←pow_mul, show 16*(5*(3*89))=21360 by decide] at h4
  have h5 : 330164^21360 ≡ 132411553114 [MOD 660331^2] := h4
  have ha : 0<330164^21360 := pow_pos (by decide : 0<330164) _
  apply glueMix114 (m:=7*17*179) (w:=31) (by decide)
  · apply glueMix114 (m:=7*17) (w:=179) (by decide)
    · apply glueMix114 (m:=7) (w:=17) (by decide)
      · exact primeMix114 (by decide) (by decide) ha
          (h5.of_dvd (show 7^2∣660331^2 by decide)) (by decide) (by decide)
      exact primeMix114 (by decide) (by decide) ha
        (h5.of_dvd (show 17^2∣660331^2 by decide)) (by decide) (by decide)
    exact primeMix114 (by norm_num) (by decide) ha
      (h5.of_dvd (show 179^2∣660331^2 by decide)) (by decide) (by decide)
  exact primeMix114 (by decide) (by decide) ha
    (h5.of_dvd (show 31^2∣660331^2 by decide)) (by decide) (by decide)

private theorem newtonMix114 (n : ℕ) :
    ∃ t : ℕ, t ≡ 1 [MOD 660331] ∧ 660331^n ∣ t^2+330165*(t+1) := by
  induction n with
  | zero => exact ⟨1,Nat.ModEq.rfl,by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,hd⟩ := ih
    let F := t^2+330165*(t+1)
    have hF : F ≡ 0 [MOD 660331] := ((ht.pow 2).add ((ht.add_right 1).mul_left 330165)).trans
      (by decide)
    have h1 : 660331 ∣ 1+440220*(2*t+330165)+440220^2*F := by
      apply Nat.modEq_zero_iff_dvd.mp
      exact ((((ht.mul_left 2).add_right 330165).mul_left 440220).add_left 1 |>.add
        (hF.mul_left (440220^2))).trans (by decide)
    refine ⟨t+440220*F,by simpa only [mul_zero,add_zero] using ht.add (hF.mul_left 440220),?_⟩
    rw [pow_succ,show (t+440220*F)^2+330165*(t+440220*F+1)=F*(1+440220*(2*t+330165)+440220^2*F)
      by unfold F;ring]
    exact Nat.mul_dvd_mul hd h1

theorem persistMix114 (n B : ℕ) :
    ∃ k : ℕ, B ≤ k ∧ 330164^k ≡ 1 [MOD 330165] ∧ 330164^k ≡ 1 [MOD 660331] ∧
      660331^n ∣ (330164^k)^2+330165*(330164^k+1) := by
  obtain ⟨t,ht,hd⟩ := newtonMix114 n
  obtain ⟨j,hj⟩ := powerMix114.2 n t ht
  let i := j+660331^n*B
  have hi : B ≤ i := le_trans (Nat.le_mul_of_pos_left B (pow_pos (by decide : 0<660331) n))
    (Nat.le_add_left _ _)
  have he : (330164^21360)^i ≡ t [MOD 660331^n] := by
    have hh := neutralProbe113 powerMix114.1 (dvd_mul_right (660331^n) B)
    unfold i
    rw [pow_add]
    simpa only [mul_one] using hj.mul hh
  refine ⟨21360*i,hi.trans (Nat.le_mul_of_pos_left _ (by decide)),?_,?_,?_⟩
  · rw [show 21360*i=2*(10680*i) by ring,pow_mul]
    simpa only [one_pow] using (show 330164^2 ≡ 1 [MOD 330165] by decide).pow (10680*i)
  · rw [pow_mul]
    simpa only [one_pow] using powerMix114.1.pow i
  rw [pow_mul]
  exact ((he.pow 2).add ((he.add_right 1).mul_left 330165)).dvd_iff (dvd_refl _) |>.mpr hd

end Stage114
