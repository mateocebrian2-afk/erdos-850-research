import LiftModel115
/-! Full image for powers of 2 on the complementary prime set. -/
namespace Stage115
open Stage114
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096

theorem midModel115 : fullMix114 (2^53687088) 562950037307395 := by
  have h1 : 2^16 ≡ 65536 [MOD 316912744504397422341721686025] := by decide
  have h2 := (h1.pow 9).trans (show 65536^9 ≡ 297105509078182183265021984741 [MOD 316912744504397422341721686025] by decide)
  have h3 := (h2.pow 7).trans (show 297105509078182183265021984741^7 ≡ 239838189967724069637927500606 [MOD 316912744504397422341721686025] by decide)
  have h4 := (h3.pow 13).trans (show 239838189967724069637927500606^13 ≡ 8392826612209628010027159841 [MOD 316912744504397422341721686025] by decide)
  have h5 := (h4.pow 17).trans (show 8392826612209628010027159841^17 ≡ 61327152025021814414030434131 [MOD 316912744504397422341721686025] by decide)
  have h6 := (h5.pow 241).trans (show 61327152025021814414030434131^241 ≡ 176876536708423827927313080531 [MOD 316912744504397422341721686025] by decide)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul,show 16*(9*(7*(13*(17*241))))=53687088 by decide] at h6
  have h : 2^53687088 ≡ 176876536708423827927313080531 [MOD 316912744504397422341721686025] := h6
  have hp : 0 < 2^53687088 := pow_pos (by decide : 0 < 2) _
  apply glueMix114 (m:=83886085) (w:=6710887) (by decide)
  · apply glueMix114 (m:=16777217) (w:=5) (by decide)
    · apply glueMix114 (m:=24929) (w:=673) (by decide)
      · apply glueMix114 (m:=97) (w:=257) (by decide)
        · exact primeMix114 (p:=97) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
        · exact primeMix114 (p:=257) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
      exact primeMix114 (p:=673) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
    exact primeMix114 (p:=5) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
  exact primeMix114 (p:=6710887) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)

end Stage115
