import LiftModel115
/-! Full image for powers of 34668544 on the complementary prime set. -/
namespace Stage115
open Stage114
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096

theorem midWide115 : fullMix114 (34668544^11338132) 2403816059502595 := by
  have h1 : 34668544^4 ≡ 1444582703638642675669685764096 [MOD 5778331647922583345598811734025] := by decide
  have h2 := (h1.pow 13).trans (show 1444582703638642675669685764096^13 ≡ 2391850923541943454209723407061 [MOD 5778331647922583345598811734025] by decide)
  have h3 := (h2.pow 37).trans (show 2391850923541943454209723407061^37 ≡ 2723352660886874280035351645246 [MOD 5778331647922583345598811734025] by decide)
  have h4 := (h3.pow 71).trans (show 2723352660886874280035351645246^71 ≡ 5702458659433835274481908040896 [MOD 5778331647922583345598811734025] by decide)
  have h5 := (h4.pow 83).trans (show 5702458659433835274481908040896^83 ≡ 5023170326536119467612284661036 [MOD 5778331647922583345598811734025] by decide)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,show 4*(13*(37*(71*(83))))=11338132 by decide] at h5
  have h : 34668544^11338132 ≡ 5023170326536119467612284661036 [MOD 5778331647922583345598811734025] := h5
  have hp : 0 < 34668544^11338132 := pow_pos (by decide : 0 < 34668544) _
  apply glueMix114 (m:=1837432885) (w:=1308247) (by decide)
  · apply glueMix114 (m:=34668545) (w:=53) (by decide)
    · apply glueMix114 (m:=11885) (w:=2917) (by decide)
      · apply glueMix114 (m:=5) (w:=2377) (by decide)
        · exact primeMix114 (p:=5) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
        · exact primeMix114 (p:=2377) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
      · exact primeMix114 (p:=2917) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
    · exact primeMix114 (p:=53) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
  · exact primeMix114 (p:=1308247) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)

end Stage115
