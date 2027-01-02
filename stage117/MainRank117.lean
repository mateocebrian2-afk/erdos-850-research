import LayerRank117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2300000

/-- With t external characters of the same prime period, at least
3t + r - |S| independent linear functionals of the external targets are
fixed on a whole internal class. Here r is the rank of the internal
columns, and S is the union of active primes across the three rows. -/
theorem mainRank117 {ℓ : ℕ} [Fact ℓ.Prime] {I J : Type*} [Fintype I] [Fintype J]
    {z u v s m : ℕ} {α : ℕ → I → ZMod ℓ} {β : ℕ → J → ZMod ℓ}
    (hv : 0<v) (hP : 0<pool114 u v) (hs : s∣pool114 u v)
    (hl : layer114 u v (pool114 u v) z)
    (ha : charRank117 (baseRank117 u v) s α) (hb : charRank117 (baseRank117 u v) m β) :
    let V := Submodule.span (ZMod ℓ) (Set.range (columnRank117 z u v α β))
    let R := V.map (LinearMap.fst (ZMod ℓ) _ _)
    let W := movableRank117 V
    (primesRank117 z u v).card ≤ (baseRank117 u v).primeFactors.card ∧
    Module.finrank (ZMod ℓ) R + 3*Fintype.card J =
      Module.finrank (ZMod ℓ) V + Module.finrank (ZMod ℓ) W.dualAnnihilator ∧
    Module.finrank (ZMod ℓ) R + 3*Fintype.card J ≤
      (primesRank117 z u v).card + Module.finrank (ZMod ℓ) W.dualAnnihilator ∧
    ∀ a : Fin 3 → J → ZMod ℓ, (recordsRank117 z u v α,a) ∈ V →
      ∀ M w : ℕ, 0<M → pool114 u v∣M → m∣M →
        w ≡ z [MOD v*pool114 u v] → layer114 u v M w →
        ∀ φ ∈ W.dualAnnihilator, φ (recordsRank117 w u v β) = φ a := by
  intro V R W
  obtain ⟨he,hc,hh⟩ := linearRank117 (K:=ZMod ℓ) (columnRank117 z u v α β)
  have he' : Module.finrank (ZMod ℓ) (Fin 3 → J → ZMod ℓ) = 3*Fintype.card J := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [he'] at he hc
  rw [Fintype.card_coe] at hc
  refine ⟨Finset.card_le_card (supportRank117 hP hl).1,he,hc,?_⟩
  intro a haa M w hM hd hm hz hw
  exact hh _ _ _ (layerRank117 hv hM hd hs hm hz hw ha hb) haa

end Stage117

