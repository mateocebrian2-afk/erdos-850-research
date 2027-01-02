import LiftModel115
/-! Full image for powers of 53 on the complementary prime set. -/
namespace Stage115
open Stage114
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096

theorem leftWide115 : fullMix114 (53^4662588744) 33381294713092640 := by
  have h1 : 53^8 ≡ 62259690411361 [MOD 1114310836722346638653433222169600] := by decide
  have h2 := (h1.pow 243).trans (show 62259690411361^243 ≡ 577738779190102178792796918235681 [MOD 1114310836722346638653433222169600] by decide)
  have h3 := (h2.pow 11).trans (show 577738779190102178792796918235681^11 ≡ 802642308535579750819569829565281 [MOD 1114310836722346638653433222169600] by decide)
  have h4 := (h3.pow 37).trans (show 802642308535579750819569829565281^37 ≡ 367930724512164219004559269390561 [MOD 1114310836722346638653433222169600] by decide)
  have h5 := (h4.pow 71).trans (show 367930724512164219004559269390561^71 ≡ 474028464752424980371545283209761 [MOD 1114310836722346638653433222169600] by decide)
  have h6 := (h5.pow 83).trans (show 474028464752424980371545283209761^83 ≡ 372439968319857086026615656925281 [MOD 1114310836722346638653433222169600] by decide)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul,show 8*(243*(11*(37*(71*(83)))))=4662588744 by decide] at h6
  have h : 53^4662588744 ≡ 372439968319857086026615656925281 [MOD 1114310836722346638653433222169600] := h6
  have hp : 0 < 53^4662588744 := pow_pos (by decide : 0 < 53) _
  apply glueMix114 (m:=1043165459784145) (w:=32) (by decide)
  · apply glueMix114 (m:=797376535) (w:=1308247) (by decide)
    · apply glueMix114 (m:=34668545) (w:=23) (by decide)
      · apply glueMix114 (m:=11885) (w:=2917) (by decide)
        · apply glueMix114 (m:=5) (w:=2377) (by decide)
          · exact primeMix114 (p:=5) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
          · exact primeMix114 (p:=2377) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
        · exact primeMix114 (p:=2917) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
      · exact primeMix114 (p:=23) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
    · exact primeMix114 (p:=1308247) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
  · exact twoModel115 (b:=5) hp (by decide) (h.of_dvd (by decide)) (by decide) (by decide)

end Stage115
