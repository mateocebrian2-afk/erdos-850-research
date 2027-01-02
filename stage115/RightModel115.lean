import LiftModel115
/-! Full image for powers of 6710887 on the complementary prime set. -/
namespace Stage115
open Stage114
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096

theorem rightModel115 : fullMix114 (6710887^5376) 171798702080 := by
  have h1 : 6710887^256 ≡ 4859315387107480074241 [MOD 29514794036372596326400] := by decide
  have h2 := (h1.pow 3).trans (show 4859315387107480074241^3 ≡ 23129779843378755102721 [MOD 29514794036372596326400] by decide)
  have h3 := (h2.pow 7).trans (show 23129779843378755102721^7 ≡ 8134302581844199331841 [MOD 29514794036372596326400] by decide)
  rw [←pow_mul,←pow_mul,show 256*(3*7)=5376 by decide] at h3
  have h : 6710887^5376 ≡ 8134302581844199331841 [MOD 29514794036372596326400] := h3
  have hp : 0 < 6710887^5376 := pow_pos (by decide : 0 < 6710887) _
  apply glueMix114 (m:=83886085) (w:=2048) (by decide)
  · apply glueMix114 (m:=16777217) (w:=5) (by decide)
    · apply glueMix114 (m:=24929) (w:=673) (by decide)
      · apply glueMix114 (m:=97) (w:=257) (by decide)
        · exact primeMix114 (p:=97) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
        · exact primeMix114 (p:=257) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
      exact primeMix114 (p:=673) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
    exact primeMix114 (p:=5) (by norm_num) (by decide) hp (h.of_dvd (by decide)) (by decide) (by decide)
  exact twoModel115 (b:=11) hp (by decide) (h.of_dvd (by decide)) (by decide) (by decide)

end Stage115
