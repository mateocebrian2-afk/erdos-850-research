import Anchors116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- For an actual match, ruling out all fully saturated triples at M
gives a much smaller finite range than the general recovery estimate. -/
theorem tight116 {x y u v M : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    (hm : 0<M) (hd : pool114 u v∣M)
    (hf : ∀ f : triple116 u v, anchors116 u v f → ¬rooted116 u v f M) :
    ∃ i : ℕ, i≤2 ∧ num112 x y i∣M ∧
      u*(x*(x+1))+v ≤ (v/den112 x y i)*num112 x y i ∧
      (v/den112 x y i)*num112 x y i ≤ v*M := by
  have hl := layer114_of_match hx hxy hs hu hv hc he hm hd Nat.ModEq.rfl
  have hh : ∃ i : ℕ, i≤2 ∧ num112 x y i∣M := by
    by_contra! h
    have hfull : full116 u v M x := by
      intro i hi
      have hh := normalize114 hx hxy hs hu hv hc he hi
      rw [hh.1]
      exact saturate116 hm hh.2.2 Nat.ModEq.rfl (h i hi)
    obtain ⟨f,ha,hr⟩ := anchorsAt116 hm hd hl hfull
    exact hf f ha hr
  obtain ⟨i,hi,hdiv⟩ := hh
  refine ⟨i,hi,hdiv,?_,Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.le_of_dvd hm hdiv)⟩
  obtain ⟨_,_,_,_,_,_,_,hz,_⟩ := row112 hx hxy hs hu hv hc he hi
  rw [hz]
  unfold poly112
  split_ifs <;> gcongr <;> omega

end Stage116
