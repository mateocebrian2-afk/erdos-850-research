import RootsWide115

/-! A common lower class with all three required vanishing coordinates. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 5888

theorem crtWide115 (n : ℕ) (hn : 12≤n) :
    ∃ x : ℕ, 53∣x ∧ 5888∣x+1 ∧ 1308247∣x+2 ∧
      53^n∣poly112 x 34668545 1 0 ∧ 34668544^n∣poly112 x 34668545 1 1 ∧
      1308247^n∣poly112 x 34668545 1 2 := by
  obtain ⟨l,hl,e0⟩ := rootWide115 (a:=0) (p:=53) (d:=1) (c:=36)
    (by decide) (by decide) n
  obtain ⟨b,hb,e1⟩ := binaryWide115 n
  obtain ⟨r,hr,e2⟩ := rootWide115 (a:=1308245) (p:=1308247) (d:=0) (c:=872164)
    (by decide) (by decide) n
  obtain ⟨v,hv1,hv2⟩ := Nat.chineseRemainder
    (((show Nat.Coprime 53 34668544 by decide).pow_left n).pow_right n) l b
  obtain ⟨x,hx,h2⟩ := Nat.chineseRemainder
    (((show Nat.Coprime (53*34668544) 1308247 by decide).pow_left n).pow_right n) v r
  have h0 := (hx.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right 53 34668544) n)).trans hv1
  have h1 := (hx.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left 34668544 53) n)).trans hv2
  have hn' : n≠0 := by omega
  refine ⟨x,Nat.modEq_zero_iff_dvd.mp ((h0.of_dvd (dvd_pow_self 53 hn')).trans hl),
    ((h1.add_right 1).dvd_iff ((show 5888∣34668544 by decide).trans (dvd_pow_self _ hn'))).mpr hb,?_,?_,?_,?_⟩
  · have hh := ((h2.of_dvd (dvd_pow_self _ hn')).trans hr).add_right 2
    exact (hh.dvd_iff (dvd_refl _)).mpr (by decide)
  · exact (((((h0.add_right 1).mul (h0.add_right 2)).mul_left 34668545).add_right 1).dvd_iff
      (dvd_refl _)).mpr e0
  · exact ((((h1.mul (h1.add_right 2)).mul_left 34668545).add_right 1).dvd_iff (dvd_refl _)).mpr e1
  · simp only [adjacentWide115,add_zero] at e2
    exact ((((h2.mul (h2.add_right 1)).mul_left 34668545).add_right 1).dvd_iff (dvd_refl _)).mpr e2

end Stage115
