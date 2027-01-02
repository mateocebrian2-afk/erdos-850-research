import Signed118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- This finiteness input follows from the S-unit theorem and disjointness. -/
def signedFinite118 (u v : ℕ) :=
  ∀ S a, family118 u v S a → ∀ r ∈ S 1, (signedSet118 u S a r).Finite

/-- Only one endpoint prime, and only arbitrarily high powers of it,
are needed. The precision may depend on the central prime. -/
def onePrimeHasse118 (u v : ℕ) :=
  ∀ S a, family118 u v S a → ∃ j : Fin 3, j.val≠1 ∧ ∃ p ∈ S j,
    ∀ r ∈ S 1, ∀ h : ℕ, ∃ n : ℕ, h≤n ∧
      ∀ b : ℕ, b<p^n → localOne118 u S a r (p^n) b → signedOne118 u S a r (p^n) b

theorem skolem118 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ht : signedFinite118 u v) (hl : onePrimeHasse118 u v) :
    ∃ W, obstruction118 u v W ∧
      (match113 u v ↔ boundedMatch117 u v
        ((pool114 u v)^(4*depth117 u v (pool114 u v*W)))) := by
  suffices hh : ∀ f : triple116 u v, anchors116 u v f → ¬survives118 f by
    obtain ⟨W,hw⟩ := (common118 hu hv hc hne).mp hh
    exact ⟨W,hw,bounded118 hu hv hc hne hw⟩
  intro f hf hs
  obtain ⟨S,a,ha,hr⟩ := signedSurvivor118 hu hv hc hne hf hs
  obtain ⟨j,hj,p,hp,h⟩ := hl S a ha
  obtain ⟨r,h1,h2⟩ := hr j hj p hp
  obtain ⟨k,hk⟩ := h2 (ht S a ha r h1)
  obtain ⟨n,hn,he⟩ := h r h1 k
  obtain ⟨b,hb,hb',hno⟩ := hk _ (pow_pos ((ha.1.1 j).2 p hp).pos _) (pow_dvd_pow p hn)
  exact hno (he b hb hb')

end Stage118
