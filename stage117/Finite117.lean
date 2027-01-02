import Grow117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def complete117 (u v A : ℕ) :=
  ∀ N : ℕ, supported114 A N → pool114 u v∣N → ∃ z : ℕ, layer114 u v N z

def bound117 (u v A b : ℕ) :=
  max (4*b) (precision116 u v (A^(4*b))+2)

/-- A finite modulus captures *all* layers on this finite prime set.
The witness of the initial test need not persist through the lifts. -/
theorem finite117 {u v A b : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hb : valid117 u v A b) :
    (∃ z : ℕ, layer114 u v (A^(bound117 u v A b)) z) ↔ complete117 u v A := by
  let k := bound117 u v A b
  let M := A^(4*b)
  have hk : 4*b≤k := le_max_left _ _
  have h4 : 0<4*b := Nat.mul_pos (by decide) hb.2.1
  have hm := hd.trans (dvd_pow_self _ h4.ne')
  have hmn : M∣A^k := pow_dvd_pow _ hk
  refine ⟨?_,fun H => H _ ⟨pow_pos hA _,fun _ hp h => hp.dvd_of_dvd_pow h⟩ (hm.trans hmn)⟩
  rintro ⟨z,hz⟩ N hs hN
  rcases branch116 hu hv hc hne hA hd (pow_pos hA (4*b)) (pow_pos hA k)
      (show precision116 u v M+2≤k from le_max_right _ _) (dvd_refl _) hmn hz with ht|ht
  · obtain ⟨_,_,hx⟩ := ht
    obtain ⟨w,_,hw⟩ := (allDepth114 hu hv hc (recover114 hu hv hc hne hx)).2 _ hs.1 hN
    exact ⟨w,hw⟩
  obtain ⟨f,hf,hr⟩ := anchorsAt116 (pow_pos hA _) hm
    (down116 (pow_pos hA _) hm hmn (pow_pos hA k) hz) ht
  obtain ⟨w,hw,_⟩ := (finiteRoot117 hu hv hc hne hA hd hb hf).mp hr N hs hN
  exact ⟨w,hw⟩

end Stage117
