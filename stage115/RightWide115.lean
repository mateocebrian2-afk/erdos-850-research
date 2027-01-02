import LiftModel115
/-! Full image for powers of 1308247 on the complementary prime set. -/
namespace Stage115
open Stage114
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096

theorem rightWide115 : fullMix114 (1308247^277992) 2704701206720 := by
  have h1 : 1308247^8 ≡ 738196822444528511978561 [MOD 7315408617632624173158400] := by decide
  have h2 := (h1.pow 243).trans (show 738196822444528511978561^243 ≡ 5639911556676315731775681 [MOD 7315408617632624173158400] by decide)
  have h3 := (h2.pow 11).trans (show 5639911556676315731775681^11 ≡ 5353743991287439648700481 [MOD 7315408617632624173158400] by decide)
  have h4 := (h3.pow 13).trans (show 5353743991287439648700481^13 ≡ 457773563657847802923841 [MOD 7315408617632624173158400] by decide)
  rw [←pow_mul,←pow_mul,←pow_mul,show 8*(243*(11*(13)))=277992 by decide] at h4
  have h : 1308247^277992 ≡ 457773563657847802923841 [MOD 7315408617632624173158400] := h4
  have hp : 0 < 1308247^277992 := pow_pos (by decide : 0 < 1308247) _
  apply glueMix114 (m:=42260956355) (w:=64) (by decide)
  · apply glueMix114 (m:=797376535) (w:=53) (by decide)
    · apply glueMix114 (m:=34668545) (w:=23) (by decide)
      · apply glueMix114 (m:=11885) (w:=2917) (by decide)
        · apply glueMix114 (m:=5) (w:=2377) (by decide)
          · exact primeMix114 (p:=5) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
          · exact primeMix114 (p:=2377) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
        · exact primeMix114 (p:=2917) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
      · exact primeMix114 (p:=23) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
    · exact primeMix114 (p:=53) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
  · exact twoModel115 (b:=6) hp (by decide) (h.of_dvd (by decide)) (by decide) (by decide)

end Stage115
