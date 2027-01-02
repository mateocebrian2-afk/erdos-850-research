import LiftModel115
/-! Full image for powers of 5 on the complementary prime set. -/
namespace Stage115
open Stage114
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096

theorem leftModel115 : fullMix114 (5^858993408) 115292167640554496 := by
  have h1 : 5^256 ≡ 1297082152279610527343033511214081 [MOD 13292283919257721261175726345814016] := by decide
  have h2 := (h1.pow 9).trans (show 1297082152279610527343033511214081^9 ≡ 193731125759144652617021036583937 [MOD 13292283919257721261175726345814016] by decide)
  have h3 := (h2.pow 7).trans (show 193731125759144652617021036583937^7 ≡ 8863091701598356733458074764870657 [MOD 13292283919257721261175726345814016] by decide)
  have h4 := (h3.pow 13).trans (show 8863091701598356733458074764870657^13 ≡ 1615382690031651631836345002275841 [MOD 13292283919257721261175726345814016] by decide)
  have h5 := (h4.pow 17).trans (show 1615382690031651631836345002275841^17 ≡ 7260036117840147405660929507062785 [MOD 13292283919257721261175726345814016] by decide)
  have h6 := (h5.pow 241).trans (show 7260036117840147405660929507062785^241 ≡ 4954113354377325717565835044107265 [MOD 13292283919257721261175726345814016] by decide)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul,show 256*(9*(7*(13*(17*241))))=858993408 by decide] at h6
  have h : 5^858993408 ≡ 4954113354377325717565835044107265 [MOD 13292283919257721261175726345814016] := h6
  have hp : 0 < 5^858993408 := pow_pos (by decide : 0 < 5) _
  apply glueMix114 (m:=112590007461479) (w:=1024) (by decide)
  · apply glueMix114 (m:=16777217) (w:=6710887) (by decide)
    · apply glueMix114 (m:=24929) (w:=673) (by decide)
      · apply glueMix114 (m:=97) (w:=257) (by decide)
        · exact primeMix114 (p:=97) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
        · exact primeMix114 (p:=257) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
      exact primeMix114 (p:=673) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
    exact primeMix114 (p:=6710887) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
  exact twoModel115 (b:=10) hp (by decide) (h.of_dvd (by decide)) (by decide) (by decide)

end Stage115
