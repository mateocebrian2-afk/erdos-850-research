import LiftFamily117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem mixLock117 {p a b S : ℕ} (hp : p=47 ∨ p=139)
    (hb : b=279896574222 ∨ b=16777216 ∨ b=110881854592)
    (ha : 0<a) (he : a ≡ b [MOD modulusFamily117^2])
    (hc : (97*p).Coprime S) (hs : fullMix114 (a^2208) S) :
    fullMix114 (a^2208) (97*p*S) := by
  refine glueMix114 hc ?_ hs
  have w := he.pow 2208
  apply glueMix114 (by rcases hp with rfl|rfl <;> decide)
  · exact primeMix114 (w:=b^2208) (by decide) (by decide) (pow_pos ha _)
      (w.of_dvd (by decide)) (by rcases hb with rfl|rfl|rfl <;> decide)
      (by rcases hb with rfl|rfl|rfl <;> decide)
  exact primeMix114 (w:=b^2208) (by rcases hp with rfl|rfl <;> decide)
    (by omega) (pow_pos ha _) (w.of_dvd (by rcases hp with rfl|rfl <;> decide))
    (by rcases hp with rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> decide)
    (by rcases hp with rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> decide)

end Stage117
