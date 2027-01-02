import RootsModel115

/-! A common lower class with all three required vanishing coordinates. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096

theorem crtModel115 (n : ℕ) (hn : 12≤n) :
    ∃ x : ℕ, 5∣x ∧ 4096∣x+1 ∧ 6710887∣x+2 ∧
      5^n∣poly112 x 16777217 1 0 ∧ 2^n∣poly112 x 16777217 1 1 ∧
      6710887^n∣poly112 x 16777217 1 2 := by
  obtain ⟨l,hl,e0⟩ := rootModel115 (a:=0) (p:=5) (d:=1) (c:=4)
    (by decide) (by decide) n
  obtain ⟨b,hb,e1⟩ := binaryModel115 n
  obtain ⟨r,hr,e2⟩ := rootModel115 (a:=6710885) (p:=6710887) (d:=0) (c:=4473924)
    (by decide) (by decide) n
  obtain ⟨v,hv1,hv2⟩ := Nat.chineseRemainder
    (((show Nat.Coprime 5 2 by decide).pow_left n).pow_right n) l b
  obtain ⟨x,hx,h2⟩ := Nat.chineseRemainder
    (((show Nat.Coprime (5*2) 6710887 by decide).pow_left n).pow_right n) v r
  have h0 := (hx.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right 5 2) n)).trans hv1
  have h1 := (hx.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left 2 5) n)).trans hv2
  have hn' : n≠0 := by omega
  refine ⟨x,Nat.modEq_zero_iff_dvd.mp ((h0.of_dvd (dvd_pow_self 5 hn')).trans hl),
    ((h1.add_right 1).dvd_iff (pow_dvd_pow 2 hn)).mpr hb,?_,?_,?_,?_⟩
  · have hh := ((h2.of_dvd (dvd_pow_self _ hn')).trans hr).add_right 2
    exact (hh.dvd_iff (dvd_refl _)).mpr (by decide)
  · exact (((((h0.add_right 1).mul (h0.add_right 2)).mul_left 16777217).add_right 1).dvd_iff
      (dvd_refl _)).mpr e0
  · exact ((((h1.mul (h1.add_right 2)).mul_left 16777217).add_right 1).dvd_iff (dvd_refl _)).mpr e1
  · simp only [adjacentModel115,add_zero] at e2
    exact ((((h2.mul (h2.add_right 1)).mul_left 16777217).add_right 1).dvd_iff (dvd_refl _)).mpr e2

end Stage115
