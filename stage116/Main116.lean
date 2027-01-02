import MainPair116
import Tight116
import Fixed116
import Global116
import Simple116
import ProgressFamily116
import OuterGap116
import Adjust116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- If all capped tests pass then either a genuine match exists or one
fixed triple of distinct primes survives every modulus at full precision.
The second alternative need not be disjoint from the first. -/
theorem main116 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) :
    (∀ W : ℕ, 0<W → (pool114 u v).Coprime W → passes116 u v (packet116 u v W)) ↔
      match113 u v ∨ ∃ f : triple116 u v, anchors116 u v f ∧
        ∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M := by
  rw [←global116 hu hv hc hne]
  constructor
  · intro H
    exact or_iff_not_imp_left.mpr (fun hn => fixed116 hu hv hc hne hn H)
  rintro (h|⟨f,_,h⟩) M hm hd
  · obtain ⟨z,_,hz⟩ := (allDepth114 hu hv hc h).2 M hm hd
    exact ⟨z,hz⟩
  obtain ⟨z,hz,_⟩ := h M hm hd
  exact ⟨z,hz⟩

/-- A finite certificate at every possible fixed triple gives a decision
by an explicit finite search for a genuine match. -/
theorem decision116 {u v M : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hm : 0<M) (hd : pool114 u v∣M)
    (he : ∀ f : triple116 u v, anchors116 u v f → ¬rooted116 u v f M) :
    match113 u v ↔ ∃ x : ℕ, x≤span116 u v M ∧ candidate114 u v x (precision116 u v M) := by
  refine ⟨?_,fun ⟨_,_,hx⟩ => recover114 hu hv hc hne hx⟩
  intro H
  let k := precision116 u v M+2
  have hp := Nat.pos_of_dvd_of_pos hd hm
  have hN := Nat.mul_pos (pow_pos hp k) hm
  have hmn : M∣(pool114 u v)^k*M := dvd_mul_left _ _
  obtain ⟨z,_,hz⟩ := (allDepth114 hu hv hc H).2 _ hN (hd.trans hmn)
  rcases branch116 hu hv hc hne hp (dvd_refl _) hm hN (le_refl k)
      (dvd_mul_right _ _) hmn hz with ht|ht
  · exact ht
  obtain ⟨f,hf,hr⟩ := anchorsAt116 hm hd (down116 hm hd hmn hN hz) ht
  exact (he f hf hr).elim

end Stage116
